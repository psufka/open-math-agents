#!/usr/bin/env python3
"""Run the unmodified upstream checker for an immutable contributor-fork shard."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time


MANIFEST = Path("supplementary/oeis-a121571/inventory-checks.json")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
SOURCE = re.compile(r"(?:statements|proofs|reductions)/oeis-a121571(?:\.[A-Za-z0-9]+)*\.lean\Z")
SUBMISSION_SECONDS = 780
SHARD_SECONDS = 13900


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(data, items):
    require(data["schema"] == 1 and items, "Invalid batch manifest")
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


def terminate(process):
    # check.sh uses nested GNU timeout groups. Kill its descendants even if they
    # have a separate process group, while keeping other runner jobs untouched.
    parent = process.pid
    try:
        os.kill(parent, signal.SIGSTOP)
    except ProcessLookupError:
        process.wait()
        return
    rows = subprocess.check_output(["ps", "-eo", "pid=,ppid="], text=True).splitlines()
    pending = [parent]
    child_map = {}
    for row in rows:
        child, ancestor = map(int, row.split())
        child_map.setdefault(ancestor, []).append(child)
    for pid in pending:
        pending.extend(child_map.get(pid, ()))
    for pid in reversed(pending):
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    process.wait(timeout=15)


def check(item, result, budget):
    with tempfile.TemporaryDirectory(prefix="noe-inventory-check-") as workspace:
        tmp = Path(workspace)
        report_path = tmp / "verdict.json"
        with (tmp / "checker.log").open("wb") as log:
            process = subprocess.Popen(
                ["bash", "tools/check.sh", item["file"], str(report_path)],
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True
            )
            try:
                result["returncode"] = process.wait(timeout=budget)
            except subprocess.TimeoutExpired:
                terminate(process)
                result.update(verdict="timeout", reason=f"Per-file checker exceeded {budget:.0f} seconds")
                return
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
    require(re.fullmatch(r"shard-[0-9]{2}", group), "Invalid shard name")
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
    except (ValueError, OSError) as exc:
        failure = str(exc)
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
                try:
                    check(item, result, budget)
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
