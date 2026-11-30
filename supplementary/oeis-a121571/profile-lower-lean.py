#!/usr/bin/env python3
"""Localize the resource failure in the fixed Noe lower H2 v3 source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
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

# Take a final snapshot from within the service. An OOM may terminate this
# shell first, in which case the transient unit's Result is the evidence.
SERVICE_COMMAND = r'''
"$@"
status=$?
while IFS=: read -r hierarchy controllers membership; do
  if [ "$hierarchy" = 0 ]; then
    group="/sys/fs/cgroup$membership"
    for metric in memory.max memory.peak memory.swap.peak; do
      if [ -r "$group/$metric" ]; then
        read -r value < "$group/$metric"
        printf 'NOE_CGROUP %s %s\n' "$metric" "$value"
      fi
    done
    if [ -r "$group/memory.events" ]; then
      while read -r kind value; do
        printf 'NOE_CGROUP %s %s\n' "$kind" "$value"
      done < "$group/memory.events"
    fi
    break
  fi
done < /proc/self/cgroup
exit "$status"
'''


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
    unit = f"noe-lower-profile-{os.getpid()}-{sequence}.service"
    environment = [f"--setenv={name}={os.environ[name]}"
                   for name in ("PATH", "ELAN_HOME", "HOME", "OMA_FC") if name in os.environ]
    service = [
        "sudo", "-n", "systemd-run", "--wait", "--pipe", f"--unit={unit}",
        f"--uid={os.getuid()}", f"--gid={os.getgid()}", f"--working-directory={fc}",
        "--property=MemoryAccounting=yes", f"--property=MemoryMax={MEMORY_MAX}",
        "--property=MemorySwapMax=0", f"--property=RuntimeMaxSec={timeout + 15}",
        *environment,
        "/bin/bash", "-c", SERVICE_COMMAND, "noe-diagnostic", "timeout", str(timeout), *command,
    ]
    start = time.monotonic()
    emit(event="begin", stage=stage, sequence=sequence, source_sha256=SOURCE_SHA)
    errors = []
    tail = []
    kernel = {}
    with tempfile.TemporaryFile() as output:
        result = subprocess.run(service, stdout=output, stderr=subprocess.STDOUT, check=False)
        output.seek(0)
        for raw in output:
            line = raw.decode("utf-8", errors="replace").strip()
            if not line:
                continue
            if line.startswith("NOE_CGROUP "):
                fields = line.split()
                if len(fields) == 3:
                    _, key, value = fields
                    kernel[key] = int(value) if value.isdecimal() else value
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
    peak = kernel.get("memory.peak")
    if not isinstance(peak, int):
        value = properties.get("MemoryPeak", "")
        peak = int(value) if value.isdecimal() else None
    # An OOM is a resource outcome regardless of Lean's exit status.
    if unit_result == "oom-kill" or kernel.get("oom_kill", 0) or kernel.get("oom_group_kill", 0):
        outcome = "oom"
    elif result.returncode == 124 or unit_result == "timeout":
        outcome = "timeout"
    elif result.returncode == 0:
        outcome = "passed"
    elif errors:
        outcome = "compiler_error"
    else:
        outcome = "infrastructure"
    result_doc = dict(event="end", stage=stage, sequence=sequence, outcome=outcome,
                      seconds=round(time.monotonic() - start, 3), systemd_result=unit_result,
                      returncode=result.returncode, memory_peak_bytes=peak,
                      cgroup=kernel, unit_properties=properties, first_compiler_errors=errors,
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
    sys.exit(main())
