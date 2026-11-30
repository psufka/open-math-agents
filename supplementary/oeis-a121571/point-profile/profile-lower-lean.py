#!/usr/bin/env python3
"""Localize the resource failure in the fixed Noe lower H2 v3 source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time


SOURCE = Path("reductions/oeis-a121571.R1.H3.R1.H4.R1.H2.R1.lean")
SOURCE_SHA = "e13f11ebe5fed94b5eb1e2d4a2bc92567194da8f2438182b4bd9c973741e90d3"
PARENT = Path("reductions/oeis-a121571.R1.H3.R1.H4.R1.lean")
PARENT_BLOB = "07e0d2c8cb589720f955d49a88222bbe7e36a75e"
PARENT_MODULE = "OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1"
MEMORY_MAX = 7_000_000_000
MAX_PROBES = 8
DECL = re.compile(r"^(?:private )?(?:noncomputable )?(?:def|theorem) ([A-Za-z0-9_]+)\b")
SCOPE = re.compile(r"^(namespace|section|end) ([A-Za-z0-9_.]+)\s*$")
SCOPED_OPTION = re.compile(r"^set_option .* in\s*$")
COMPILER_ERROR = re.compile(r":\d+:\d+: error:|(?:^|\s)error:", re.IGNORECASE)

WORKER_MARKER = "NOE_SERVICE_WORKER "
CGROUP_ROOT = Path("/sys/fs/cgroup")
PAGE_SIZE = os.sysconf("SC_PAGE_SIZE")


def cgroup_path(membership=Path("/proc/self/cgroup"), root=CGROUP_ROOT):
    for line in membership.read_text().splitlines():
        if line.startswith("0::/"):
            path = (root / line[4:]).resolve()
            if root.resolve() in path.parents:
                return path
    raise ValueError("no non-root cgroup v2 membership")


def cgroup_snapshot(group):
    metrics = {}
    for metric in ("memory.max", "memory.swap.max", "memory.peak", "memory.swap.peak"):
        try:
            value = (group / metric).read_text().strip()
            metrics[metric] = int(value) if value.isdecimal() else value
        except OSError:
            continue
    try:
        for line in (group / "memory.events").read_text().splitlines():
            key, value = line.split()
            metrics[key] = int(value)
    except OSError:
        pass
    return metrics


def valid_cap(metrics):
    cap = metrics.get("memory.max")
    return (type(cap) is int and abs(cap - MEMORY_MAX) < PAGE_SIZE
            and type(metrics.get("memory.swap.max")) is int and metrics["memory.swap.max"] == 0)


def worker_arguments(command):
    if (len(command) == 3 and command[:2] == ["lake", "build"]
            and re.fullmatch(r"OMAReductions\.R_[A-Za-z0-9_]+", command[2])):
        return True
    return (len(command) == 4 and command[:3] == ["lake", "env", "lean"]
            and Path(command[3]).is_absolute()
            and re.fullmatch(r"Probe[0-9]{2}\.lean", Path(command[3]).name)
            and Path(command[3]).is_file())


def service_worker(argv):
    timeout, nonce, sequence, *command = argv
    if (not timeout.isdecimal() or not 0 < int(timeout) <= 1200
            or not re.fullmatch(r"[0-9a-f]{32}", nonce)
            or not re.fullmatch(r"parent|[0-9]+", sequence)
            or not worker_arguments(command)):
        raise ValueError("invalid diagnostic worker arguments")
    group = cgroup_path()
    initial = cgroup_snapshot(group)
    if not valid_cap(initial):
        raise ValueError("diagnostic worker has the wrong memory or swap cap")

    def marker(event, metrics, **extra):
        print("\n" + WORKER_MARKER + json.dumps(dict(event=event, nonce=nonce, sequence=sequence,
                                            cgroup=metrics, **extra)), flush=True)

    marker("begin", initial)
    result = subprocess.run(["/usr/bin/timeout", timeout, *command], check=False)
    marker("complete", cgroup_snapshot(group), child_returncode=result.returncode)
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


def classify_probe(markers, result, properties, errors):
    unit_result = properties.get("Result")
    if not markers or markers[0].get("event") != "begin":
        return "infrastructure"
    initial = markers[0].get("cgroup")
    if not isinstance(initial, dict) or not valid_cap(initial):
        return "infrastructure"
    if len(markers) == 1:
        return "oom" if unit_result == "oom-kill" else "infrastructure"
    if len(markers) != 2 or markers[1].get("event") != "complete":
        return "infrastructure"
    metrics = markers[1].get("cgroup")
    if not isinstance(metrics, dict) or not valid_cap(metrics):
        return "infrastructure"
    if (unit_result == "oom-kill"
            or any(type(metrics.get(key)) is int and metrics[key] > initial.get(key, 0)
                   for key in ("oom_kill", "oom_group_kill"))):
        return "oom"
    rc = markers[1].get("child_returncode")
    if type(rc) is not int or result != (rc if rc >= 0 else 128 - rc):
        return "infrastructure"
    if rc == 124 or unit_result == "timeout":
        return "timeout"
    if rc == 0:
        peak = metrics.get("memory.peak")
        return "passed" if type(peak) is int and peak > 0 and unit_result in (None, "success") else "infrastructure"
    return "compiler_error" if errors else "infrastructure"


def emit(**record):
    print("NOE_LOWER_PROFILE " + json.dumps(record, separators=(",", ":")), flush=True)


def source_bytes():
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError(f"{SOURCE} is not the fixed v3 H2 source")
    return raw


def close_prefix(lines, stop):
    stack = []
    for line in lines[:stop]:
        scope = SCOPE.fullmatch(line)
        if not scope:
            continue
        command, name = scope.groups()
        if command == "end":
            if not stack or stack.pop() != name:
                raise ValueError(f"unexpected final scope: {name}")
        else:
            stack.append(name)
    return "\n".join(lines[:stop] + ["end " + name for name in reversed(stack)]) + "\n"


def declaration_prefixes(raw):
    lines = raw.decode("utf-8").splitlines()
    boundaries = []
    for i, line in enumerate(lines):
        decl = DECL.match(line)
        if decl:
            start = i
            while start and SCOPED_OPTION.fullmatch(lines[start - 1]):
                start -= 1
            boundaries.append((start, decl.group(1)))
    if not boundaries or boundaries[-1][1] != "main":
        raise ValueError("unexpected lower partition declaration layout")
    prefixes = [("header", close_prefix(lines, boundaries[0][0]))]
    for (start, name), (following, _) in zip(boundaries, boundaries[1:]):
        stop = next((i for i in range(start + 1, following)
                     if SCOPE.fullmatch(lines[i])), following)
        prefixes.append((name, close_prefix(lines, stop)))
    # The last prefix is the complete original source, including its scopes.
    prefixes.append(("main", raw.decode("utf-8")))
    return prefixes


def stage_dependencies(fc):
    catalogue = json.loads(Path("data/catalog.json").read_bytes())
    commit = subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"], text=True).strip()
    if commit != catalogue["meta"]["upstreamCommit"]:
        raise ValueError("OMA_FC does not point to the project's pinned Formal Conjectures commit")
    blob = subprocess.check_output(["git", "hash-object", "--no-filters", "--", str(PARENT)], text=True).strip()
    if blob != PARENT_BLOB:
        raise ValueError("lower parent differs from the exact v3 prerequisite")
    lakefile = fc / "lakefile.toml"
    for source_dir, library, prefix in (("reductions", "OMAReductions", "R_"),
                                         ("statements", "OMAStatements", "S_")):
        # Mirror tools/check.sh: use the root's Lean files and its module
        # names. Only the known parent target is passed to Lake.
        target = fc / library
        target.mkdir(exist_ok=True)
        for source in sorted(Path(source_dir).glob("*.lean")):
            destination = prefix + re.sub(r"[^A-Za-z0-9]", "_", source.stem) + ".lean"
            shutil.copyfile(source, target / destination)
        if f'name = "{library}"' not in lakefile.read_text():
            with lakefile.open("a") as stream:
                stream.write(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n')


def run_capped(fc, stage, command, timeout, sequence):
    nonce = secrets.token_hex(16)
    unit = f"noe-lower-profile-{os.getpid()}-{sequence}-{nonce[:8]}.service"
    environment = [f"--setenv={name}={os.environ[name]}"
                   for name in ("PATH", "ELAN_HOME", "HOME", "OMA_FC") if name in os.environ]
    service = [
        "sudo", "-n", "systemd-run", "--wait", "--pipe", f"--unit={unit}",
        f"--uid={os.getuid()}", f"--gid={os.getgid()}", f"--working-directory={fc}",
        "--property=MemoryAccounting=yes", f"--property=MemoryMax={MEMORY_MAX}",
        "--property=MemorySwapMax=0", f"--property=RuntimeMaxSec={timeout + 15}",
        *environment,
        "/usr/bin/python3", "-I", str(Path(__file__).resolve()), "--service-worker",
        str(timeout), nonce, str(sequence), *command,
    ]
    start = time.monotonic()
    emit(event="begin", stage=stage, sequence=sequence, source_sha256=SOURCE_SHA)
    errors = []
    tail = []
    markers = []
    with tempfile.TemporaryFile() as output:
        result = subprocess.run(service, stdout=output, stderr=subprocess.STDOUT, check=False)
        output.seek(0)
        for raw in output:
            line = raw.decode("utf-8", errors="replace").strip()
            if not line:
                continue
            if line.startswith(WORKER_MARKER):
                try:
                    record = json.loads(line[len(WORKER_MARKER):])
                    if (isinstance(record, dict) and record.get("nonce") == nonce
                            and record.get("sequence") == str(sequence)):
                        markers.append(record)
                except json.JSONDecodeError:
                    pass
            else:
                if len(errors) < 5 and COMPILER_ERROR.search(line):
                    errors.append(line[:800])
                tail.append(line[:400])
                tail = tail[-5:]

    show = subprocess.run(["sudo", "-n", "systemctl", "show", unit,
                           "-p", "Result", "-p", "ExecMainStatus", "-p", "MemoryPeak",
                           "-p", "MemoryMax", "-p", "MemorySwapMax"], capture_output=True,
                          text=True, check=False)
    properties = dict(line.split("=", 1) for line in show.stdout.splitlines() if "=" in line)
    unit_result = properties.get("Result")
    kernel = markers[-1].get("cgroup", {}) if markers else {}
    if not isinstance(kernel, dict):
        kernel = {}
    # Begin-time memory is not the probe's peak if the OOM killed the worker.
    peak = kernel.get("memory.peak") if len(markers) == 2 else None
    if not isinstance(peak, int):
        value = properties.get("MemoryPeak", "")
        peak = int(value) if value.isdecimal() else None
    outcome = classify_probe(markers, result.returncode, properties, errors)
    result_doc = dict(event="end", stage=stage, sequence=sequence, outcome=outcome,
                      seconds=round(time.monotonic() - start, 3), systemd_result=unit_result,
                      returncode=result.returncode, memory_peak_bytes=peak,
                      cgroup=kernel, unit_properties=properties, first_compiler_errors=errors,
                      worker_events=[marker.get("event") for marker in markers],
                      child_returncode=markers[-1].get("child_returncode") if markers else None,
                      output_tail=tail, source_sha256=SOURCE_SHA)
    emit(**result_doc)
    return outcome


def run_profile(fc, prefixes):
    stage_dependencies(fc)
    if run_capped(fc, "prerequisite", ["lake", "build", PARENT_MODULE], 1200, "parent") != "passed":
        emit(event="summary", outcome="prerequisite_failed")
        return 1

    checks = 0
    with tempfile.TemporaryDirectory(prefix="noe-lower-profile-", dir=fc) as directory:
        def probe(i, recheck=False):
            nonlocal checks
            assert checks < MAX_PROBES
            name, text = prefixes[i]
            path = Path(directory) / f"Probe{checks:02}.lean"
            path.write_text(text, encoding="utf-8")
            checks += 1
            stage = name + (" (recheck)" if recheck else "")
            return run_capped(fc, stage, ["lake", "env", "lean", str(path)], 180, checks)

        low, high = 0, len(prefixes) - 1
        start = probe(low)
        if start != "passed":
            emit(event="summary", outcome="header_failed", header=start, probes=checks)
            return 1
        final = probe(high)
        if final == "passed":
            emit(event="summary", outcome="completed", probes=checks)
            return 0
        blocking = {"oom", "compiler_error"}
        if final not in blocking:
            emit(event="summary", outcome="not_bracketed", final=final, probes=checks)
            return 1
        failure = final
        while high - low > 1 and checks < MAX_PROBES:
            mid = (low + high) // 2
            outcome = probe(mid)
            if outcome == "passed":
                low = mid
            elif outcome in blocking:
                high, failure = mid, outcome
            else:
                emit(event="summary", outcome="interrupted", stage=prefixes[mid][0], observed=outcome, probes=checks)
                return 1
        if high - low > 1:
            emit(event="summary", outcome="not_localized", last_passing=prefixes[low][0],
                 first_observed_problem=prefixes[high][0], probes=checks)
            return 1
        confirmation = probe(high, recheck=True) if checks < MAX_PROBES else None
        emit(event="summary", outcome="localized" if confirmation in (None, failure) else "inconsistent",
             last_passing=prefixes[low][0], first_observed_problem=prefixes[high][0],
             observed=failure, recheck=confirmation, probes=checks)
    # A successful diagnosis must not prevent the official checker step.
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-prefixes", action="store_true",
                        help="verify the input digest and print declarations without invoking Lean")
    args = parser.parse_args()
    try:
        prefixes = declaration_prefixes(source_bytes())
        if args.list_prefixes:
            emit(event="prefixes", file=str(SOURCE), source_sha256=SOURCE_SHA,
                 declarations=[name for name, _ in prefixes])
            return 0
        return run_profile(Path(os.environ["OMA_FC"]).resolve(), prefixes)
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
        emit(event="summary", outcome="infrastructure", reason=str(exc))
        return 1


if __name__ == "__main__":
    if sys.argv[1:2] == ["--service-worker"]:
        try:
            sys.exit(service_worker(sys.argv[2:]))
        except (ValueError, OSError) as exc:
            print(f"Diagnostic worker: {exc}", file=sys.stderr, flush=True)
            sys.exit(125)
    sys.exit(main())

