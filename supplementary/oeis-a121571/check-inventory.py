#!/usr/bin/env python3
"""Run the unmodified upstream checker for an immutable contributor-fork shard."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


MANIFEST = Path("supplementary/oeis-a121571/inventory-checks.json")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
SOURCE = re.compile(r"(?:statements|proofs|reductions)/oeis-a121571(?:\.[A-Za-z0-9]+)*\.lean\Z")
SUBMISSION_SECONDS = 600
MEMORY_LIMIT = "6G"
SHARD_SECONDS = 660


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(data, items):
    require(data["schema"] == 1 and len(items) == 1 and set(data["groups"]) == {"shard-01", "shard-02"},
            "Expected one assigned reduction in each of two isolated shards")
    for item in items:
        require(SOURCE.fullmatch(item["file"]) and item["file"].startswith(("proofs/", "reductions/")),
                "Noncanonical submission path")
        require(item["parent"] in item["ancestors"] and item["ancestors"][item["parent"]] == item["parent_blob"],
                "Missing immediate parent")
        require(all(SOURCE.fullmatch(path) and not path.startswith("proofs/") and HEX40.fullmatch(digest)
                    for path, digest in item["ancestors"].items()), "Invalid ancestor closure")
        require(Path(item["file"]).is_file() and sha(Path(item["file"]).read_bytes()) == item["sha256"],
                f"Wrong submission bytes for {item['file']}")
    common = dict(data["tooling"])
    for item in items:
        for path, digest in item["ancestors"].items():
            require(path not in common or common[path] == digest, f"Conflicting archive path {path}")
            common[path] = digest
    for path, digest in common.items():
        require(blob(Path(path).read_bytes()) == digest, f"Wrong Git blob for {path}")


def axioms(report, theorem):
    text = report.get("log", "")
    name = re.escape(f"'{theorem}'")
    results = re.findall(name + r" depends on axioms: \[([^\]]*)\]", text)
    if not results and not re.search(name + r" does not depend on any axioms", text):
        return None
    return sorted({part.strip() for result in results for part in result.split(",") if part.strip()})


def host_memory(enforce=True):
    fields = dict(re.findall(r"^(MemTotal|MemAvailable):\s+(\d+) kB$",
                             Path("/proc/meminfo").read_text(), re.M))
    require(set(fields) == {"MemTotal", "MemAvailable"}, "Cannot read Linux host memory")
    if enforce:
        require(int(fields["MemAvailable"]) >= 13 * 1024 * 1024,
                "Linux runner lacks 13 GiB available memory before checking")
    return {"host_total_bytes": int(fields["MemTotal"]) * 1024,
            "host_available_before_bytes": int(fields["MemAvailable"]) * 1024}


def service_action(*command):
    return subprocess.run(
        ["sudo", "-n", *command], capture_output=True, text=True, timeout=15, check=False
    )


def service_state(unit):
    response = service_action(
        "systemctl", "show", unit, "-p", "Result", "-p", "MemoryPeak", "-p", "MemoryMax",
        "-p", "OOMPolicy", "-p", "ExecMainStatus",
    )
    return dict(line.split("=", 1) for line in response.stdout.splitlines() if "=" in line)


def command_for(unit, memory, budget, item, report_path, isolation_path):
    # The runner, journal, and Python receipt writer are outside this service's
    # cgroup. Lean and nested Lake/coreutils children all inherit its cap.
    settings = {"MemoryAccounting": "yes", "MemoryMax": memory, "MemorySwapMax": "0",
                "OOMPolicy": "kill", "RuntimeMaxSec": str(max(1, int(budget))),
                "TimeoutStopSec": "15", "KillMode": "control-group"}
    # systemd's caller runs as root via sudo, but the verified submission runs
    # as the ordinary Actions account with only the required Lean environment.
    keys = ("PATH", "HOME", "ELAN_HOME", "OMA_FC", "LEAN_NUM_THREADS")
    guard = r'''
set -euo pipefail
group=
while IFS=: read -r hierarchy controllers path; do
  if [ "$hierarchy" = 0 ] && [ -z "$controllers" ]; then group="$path"; fi
done < /proc/self/cgroup
test -n "$group"
test "$(cat "/sys/fs/cgroup$group/memory.max")" = "$1"
test "$(cat "/sys/fs/cgroup$group/memory.swap.max")" = 0
printf '%s\n' "$1" 0 > "$2"
code=0
/usr/bin/bash tools/check.sh "$3" "$4" || code=$?
if [ -r "/sys/fs/cgroup$group/memory.peak" ]; then
  cat "/sys/fs/cgroup$group/memory.peak" >> "$2"
fi
exit "$code"
'''
    return [
        "sudo", "-n", "systemd-run", "--quiet", "--wait", "--pipe",
        f"--unit={unit}", f"--uid={os.getuid()}", f"--gid={os.getgid()}",
        f"--working-directory={Path.cwd()}",
        *(f"--property={key}={value}" for key, value in settings.items()),
        *(f"--setenv={key}={os.environ[key]}" for key in keys),
        "/usr/bin/bash", "-c", guard, "isolated-checker", str(int(memory[:-1]) * 2**30),
        str(isolation_path), item["file"], str(report_path),
    ]


def await_headroom(result, end):
    started = time.monotonic()
    maximum = min(end, started + 45)
    while True:
        last = host_memory(enforce=False)
        if (last["host_available_before_bytes"] >= 13 * 2**30):
            result["host_recovery_seconds"] = round(time.monotonic() - started, 3)
            return last
        remaining = maximum - time.monotonic()
        if remaining <= 0:
            result["host_memory_before_admission"] = last
            result["host_recovery_seconds"] = round(time.monotonic() - started, 3)
            raise ValueError("Linux runner lacks 13 GiB available memory before checking")
        time.sleep(min(3, remaining))


def check(item, result, budget, memory):
    end = time.monotonic() + budget
    measured_host = await_headroom(result, end - 10)
    budget = end - time.monotonic()
    require(budget > 10, "Checker budget exhausted awaiting host memory")
    result["isolation"] = measured_host
    with tempfile.TemporaryDirectory(prefix="noe-inventory-check-") as workspace:
        tmp = Path(workspace)
        report_path = tmp / "verdict.json"
        isolation_path = tmp / "memory-limit"
        unit = (f"noe-inventory-{result['run_id']}-{result['run_attempt']}-"
                f"{result['group']}-{item['sha256'][:12]}.service")
        with (tmp / "checker.log").open("wb") as log:
            try:
                process = subprocess.run(
                    command_for(unit, memory, budget, item, report_path, isolation_path),
                    stdout=log, stderr=subprocess.STDOUT, timeout=budget + 30, check=False,
                )
                result["returncode"] = process.returncode
                isolation = {**measured_host, **service_state(unit)}
                result["isolation"] = isolation
                expected = int(memory[:-1]) * 2**30
                lines = isolation_path.read_text().splitlines() if isolation_path.is_file() else []
                require(len(lines) >= 2 and lines[:2] == [str(expected), "0"],
                        "Checker did not verify the hard memory and swap limits before launch")
                isolation["verified_memory_limit_bytes"] = expected
                isolation["verified_swap_limit_bytes"] = 0
                if len(lines) == 3 and lines[2].isdigit():
                    isolation["MemoryPeak"] = lines[2]
                elif not isolation.get("MemoryPeak", "").isdigit():
                    isolation["MemoryPeak"] = None
                require(isolation["MemoryPeak"] is not None, "Memory peak measurement unavailable")
                if isolation.get("Result") == "oom-kill":
                    result["reason"] = f"Lean exceeded the isolated {memory} memory limit"
                    return
                if isolation.get("Result") == "timeout":
                    result.update(verdict="timeout", reason=f"Isolated checker exceeded {budget:.0f} seconds")
                    return
            except subprocess.TimeoutExpired:
                service_action("systemctl", "kill", "--signal=KILL", unit)
                result.update(verdict="timeout", reason=f"Checker service exceeded {budget:.0f} seconds")
                return
            finally:
                service_action("systemctl", "stop", unit)
                service_action("systemctl", "reset-failed", unit)
        if not report_path.is_file():
            result["reason"] = f"Checker produced no verdict (exit {result['returncode']})"
            return
        report = json.loads(report_path.read_bytes())
        result["checker_report"] = report
        result["axioms"] = axioms(report, item["theorem"])
        result["reason"] = report["reason"]
        identity = all(report.get(key) == item[key] for key in ("file", "target", "theorem"))
        identity &= report.get("prerequisite") == item["parent"] and report.get("ok") is True
        if not identity:
            result["reason"] = "Checker report identity differs from the assigned file"
        elif (result["returncode"] == 0 and report["verdict"] == "accepted"
              and 0 < int(isolation["MemoryPeak"]) <= expected
              and result["axioms"] is not None and set(result["axioms"]) <= ALLOWED_AXIOMS):
            require(sha(Path(item["file"]).read_bytes()) == item["sha256"], "Source changed during verification")
            result["verdict"] = "accepted"
        elif report["verdict"] == "rejected":
            result["verdict"] = "timeout" if report["reason"].startswith("timeout:") else "rejected"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sparse", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_bytes())
    group = os.environ["NOE_GROUP"]
    require(re.fullmatch(r"shard-[0-9]{2,3}", group), "Invalid shard name")
    items = manifest["groups"][group]
    if args.sparse:
        paths = set(manifest["tooling"]) | {item["file"] for item in items}
        for item in items:
            paths.update(item["ancestors"])
        print("\n".join("/" + path for path in sorted(paths)))
        return
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(os.environ["GITHUB_SHA"] == head, "Checkout differs from authenticated workflow head")
    base = dict(schema=1, head=head, group=group, run_id=int(os.environ["GITHUB_RUN_ID"]),
                run_attempt=int(os.environ["GITHUB_RUN_ATTEMPT"]))
    failure = None
    try:
        require(os.environ["NOE_SETUP"] == "success", "Pinned Lean setup did not succeed")
        validate(manifest, items)
        host_memory()
    except (ValueError, OSError) as exc:
        failure = str(exc)
    isolated = group in manifest["repair"]["isolated"]
    require(not isolated or len(items) == 1, "Hard source assigned to a shared shard")
    memory = MEMORY_LIMIT
    deadline = time.monotonic() + SHARD_SECONDS
    failures = 0
    with (Path(os.environ["RUNNER_TEMP"]) / "receipt.jsonl").open("w") as output:
        for item in items:
            start = time.monotonic()
            result = dict(item, **base, verdict="fault", reason=failure, returncode=None,
                          axioms=None, checker_report=None)
            budget = min(SUBMISSION_SECONDS, deadline - start)
            if failure is None and budget <= 10:
                result.update(verdict="timeout", reason="Shard time budget exhausted before this file")
            elif failure is None:
                print(f"checking {item['file']} {item['sha256']} {memory} limit", flush=True)
                try:
                    check(item, result, budget, memory)
                except (ValueError, OSError, subprocess.SubprocessError) as exc:
                    result["reason"] = str(exc)
            result["seconds"] = round(time.monotonic() - start, 3)
            output.write(json.dumps(result, separators=(",", ":")) + "\n")
            output.flush()
            print(f"{result['verdict']} {item['file']} {result['seconds']}s", flush=True)
            failures += result["verdict"] != "accepted"
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()
