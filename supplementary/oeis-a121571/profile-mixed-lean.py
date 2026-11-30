#!/usr/bin/env python3
"""Profile canonical r81 early-prefix declarations using the lower cgroup helper."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

PARENT_ID = "oeis-a121571.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1"
SOURCE = Path(f"proofs/{PARENT_ID}.H1.lean")
SOURCE_SHA = "7e469a9940ea6c9c1a30ee6963c5dc1e87d3a589099e6da61c0e7c6416cd2379"
PARENT = Path(f"reductions/{PARENT_ID}.lean")
PARENT_BLOB = "3284d85f23b9fd5b45d58709bce439cf0834d09b"
PARENT_MODULE = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT_ID)
MAX_PROBES = 8
FOCUSED_PROBES = 11
GENERIC_ENDPOINT = "FourthExchange.PureReverse.table_with_heavy"
GENERIC_ENDPOINT_LINE = 1773
BLOCKING = {"oom", "guard", "lean_memory_limit", "compiler_error", "timeout", "killed_unattributed"}
DECL = re.compile(r"^(?:@\[[^\]]+\]\s+)?(?:private )?(?:noncomputable )?"
                  r"(?:abbrev|def|theorem|lemma|structure|inductive) ([\w.]+)\b")
SCOPE = re.compile(r"^(namespace|section|end) ([\w.]+)\s*$")
TOP = re.compile(r"^(?:open\b|set_option\b|namespace\b|section\b|end\b|/--|@\[)")
SELECTED = {
    "FourthExchange.PureReverse.table_with_heavy": "generic_bridge",
    "FourthSwapNumeral.R81.secondSteps": "archived_data",
    "SevenCount.Tally.extend": "tally_bridge",
    **{f"Prefix81.{name}": phase for name, phase in (
        ("raw", "replay_definition"), ("raw_eq", "logical_replay"),
        ("bitmap", "bitmap_materialization"), ("bitmap_eq", "kernel_replay"),
        ("base_eq", "baseline"), ("bound_check", "exchange_bound"),
        ("representable", "bitmap_bridge"),
        ("tally", "quantitative_aggregation"),
        ("count_base", "low_count"), ("above_base", "high_count_bridge"),
        ("first_count", "final_assembly"),
    )},
    **{f"Prefix81.n{i}": "slice_popcount" for i in range(17)},
    "OMA.solution": "full_original",
}


@dataclass(frozen=True)
class Checkpoint:
    declaration: str | None
    phase: str
    line: int | None
    stop: int
    closing: bytes = b""

    def metadata(self):
        return dict(declaration=self.declaration, declaration_line=self.line,
                    source_last_line=self.stop, phase=self.phase)


def verified_source(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError(f"{path} does not match the fixed r81 early-prefix SHA")
    return raw


REPAIRED_MILESTONES = {
    "Index81.prime_image": "prime_list",
    "Prefix81.raw_eq": "logical_replay",
    "Prefix81.bitmap": "bitmap_materialization",
    "Prefix81.bitmap_eq": "kernel_replay",
    "Prefix81.n0": "first_popcount",
    "OMA.solution": "full_original",
}


SHORT_STEP_MILESTONES = {
    "Prefix81.lowEdge01": "first_four_weights",
    "Prefix81.lowEdge17": "low_checkpoint_chain",
    "Prefix81.highEdge06": "high_checkpoint_chain",
    "Prefix81.certified": "linked_checkpoint_tables",
    "Prefix81.n0": "first_popcount",
    "OMA.solution": "full_original",
}


def checkpoints(raw, focus_generic=False, milestones=False):
    # This recognizer is restricted to the exact source above. Lean proof
    # continuation lines in this file are indented. Comments and scoped
    # options begin the following command and stay outside the earlier cut.
    lines = raw.decode("utf-8").splitlines(keepends=True)
    scope = []
    declarations = []
    for index, line in enumerate(lines):
        if match := SCOPE.fullmatch(line):
            kind, name = match.groups()
            if kind == "end":
                if not scope or scope.pop()[1] != name:
                    raise ValueError(f"unmatched scope on line {index+1}")
            else:
                scope.append((kind, name))
        if match := DECL.match(line):
            name = ".".join([name for kind, name in scope if kind == "namespace"] + [match[1]])
            declarations.append((index, name, tuple(scope)))
    if scope or declarations[-1][1] != "OMA.solution":
        raise ValueError("unexpected r81 early-prefix declaration layout")

    short_steps = b"private theorem lowEdge01 " in raw and b"private theorem archived_final " in raw
    selected = (SHORT_STEP_MILESTONES if short_steps else REPAIRED_MILESTONES) if milestones else SELECTED
    result = [Checkpoint(None, "imports", None, 5)]
    for start, name, enclosing in declarations:
        if not focus_generic and name not in selected:
            continue
        phase = "generic_declaration" if focus_generic else selected[name]
        if name == "OMA.solution":
            checkpoint = Checkpoint(name, phase, start+1, len(lines))
        else:
            stop = next(i for i in range(start+1, len(lines))
                        if DECL.match(lines[i]) or TOP.match(lines[i]))
            while not lines[stop-1].strip():
                stop -= 1
            closing = "".join(f"end {scope_name}\n" for _, scope_name in reversed(enclosing))
            checkpoint = Checkpoint(name, phase, start+1, stop, closing.encode())
        result.append(checkpoint)
        if focus_generic and name == GENERIC_ENDPOINT:
            break
    if focus_generic:
        if (result[-1].declaration != GENERIC_ENDPOINT or result[-1].stop != GENERIC_ENDPOINT_LINE
                or len(result)-1 > 2**(FOCUSED_PROBES-2)):
            raise ValueError("focused generic interval differs from the known guard endpoint")
    elif {item.declaration for item in result[1:]} != set(selected):
        raise ValueError("curated declarations are missing or changed")
    if not all(a.stop < b.stop for a, b in zip(result, result[1:])):
        raise ValueError("overlapping checkpoint boundaries")
    return result


def probe_source(lines, checkpoint):
    return b"".join(lines[:checkpoint.stop]) + checkpoint.closing


def emit(**record):
    print("NOE_MIXED_PROFILE " + json.dumps(
        dict(source=str(SOURCE), source_sha256=SOURCE_SHA, prerequisite_git_blob=PARENT_BLOB, **record),
        separators=(",", ":")), flush=True)


def profile_search(points, probe):
    """Bracket around first observed failing prefix, with one confirmation."""
    used = 0

    def run(i, recheck=False):
        nonlocal used
        if used >= MAX_PROBES:
            raise ValueError("probe budget exhausted")
        used += 1
        return probe(points[i], used, recheck)

    lower, upper = 0, len(points)-1
    lower_result = run(lower)
    if lower_result != "passed":
        return dict(outcome="imports_failed", observed=lower_result, probes=used)
    upper_result = run(upper)
    if upper_result not in BLOCKING:
        return dict(outcome="completed" if upper_result == "passed" else "not_bracketed",
                    observed=upper_result, probes=used)

    # Probe the logical replay early to distinguish generic/archive work
    # from the two large numerical replays in the usual failure scenario.
    preferred = next(i for i, item in enumerate(points) if item.phase == "logical_replay")
    while upper-lower > 1 and used < MAX_PROBES-1:
        capacity = 2**(MAX_PROBES-2-used)
        use_preferred = lower < preferred < upper and max(preferred-lower, upper-preferred) <= capacity
        mid = preferred if use_preferred else (lower+upper)//2
        observed = run(mid)
        if observed == "passed":
            lower = mid
        elif observed in BLOCKING:
            upper, upper_result = mid, observed
        else:
            return dict(outcome="interrupted", checkpoint=points[mid].metadata(),
                        observed=observed, probes=used)

    confirmation = run(upper, recheck=True)
    return dict(outcome="inconsistent" if confirmation != upper_result else
                "bracketed" if upper-lower == 1 else "bounded_but_unresolved",
                last_passing=points[lower].metadata(),
                first_observed_problem=points[upper].metadata(),
                observed=upper_result, recheck=confirmation, probes=used)


def profile_generic(points, probe):
    """Narrow the already observed generic guard endpoint, then recheck."""
    # The exact pinned source's endpoint already hit the physical guard twice.
    # Spend the extra slot confirming the localized boundary in this run.
    low, high = 0, len(points)-1
    used = 1
    first = probe(points[low], used, False)
    if first != "passed":
        return dict(outcome="imports_failed", observed=first, probes=used)
    upper_observation = "guard"
    while high-low > 1 and used < FOCUSED_PROBES-1:
        mid = (low+high)//2
        used += 1
        observed = probe(points[mid], used, False)
        if observed == "passed":
            low = mid
        elif observed in BLOCKING:
            high, upper_observation = mid, observed
        else:
            return dict(outcome="interrupted", checkpoint=points[mid].metadata(),
                        observed=observed, probes=used)
    used += 1
    confirmation = probe(points[high], used, True)
    return dict(outcome="inconsistent" if confirmation != upper_observation else
                "bracketed" if high-low == 1 else "bounded_but_unresolved",
                last_passing=points[low].metadata(), first_observed_problem=points[high].metadata(),
                observed=upper_observation, recheck=confirmation, probes=used)


def load_probe_helper(path):
    spec = importlib.util.spec_from_file_location("noe_lower_probe", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.SOURCE_SHA = SOURCE_SHA
    module.PARENT = PARENT
    module.PARENT_BLOB = PARENT_BLOB
    module.PARENT_MODULE = PARENT_MODULE
    return module


ANON_LIMIT_BYTES = 5_500_000_000
AVAILABLE_FLOOR_BYTES = 900_000_000
LEAN_ERROR = re.compile(r"^(.*?\.lean):(\d+):(\d+): error: (.*)")
LEAN_MEMORY = re.compile(r"excessive memory consumption|memory limit|out of memory", re.I)


def proc_kib(text, key):
    match = re.search(rf"^{re.escape(key)}:\s+(\d+)\s+kB$", text, re.M)
    return int(match[1])*1024 if match else None


def process_memory(group, root=Path("/proc")):
    """Collect anonymous memory only from our own process group."""
    total = samples = 0
    members = set()
    for process in root.iterdir():
        if not process.name.isdecimal():
            continue
        try:
            fields = (process/"stat").read_text().rsplit(")", 1)[1].split()
            if int(fields[2]) != group:
                continue
        except (OSError, IndexError, ValueError):
            continue
        members.add(int(process.name))
        try:
            rollup = (process/"smaps_rollup").read_text()
        except OSError:
            continue
        anon = proc_kib(rollup, "Pss_Anon")
        if anon is None:
            anon = proc_kib(rollup, "Anonymous")
        if anon is not None:
            total += anon
            samples += 1
    available = proc_kib((root/"meminfo").read_text(), "MemAvailable")
    if available is None:
        raise ValueError("Linux MemAvailable is unavailable")
    return total if samples else None, available, members, samples


def stop_group(child):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(child.pid, sig)
        except ProcessLookupError:
            return
        if sig == signal.SIGTERM:
            time.sleep(0.4)


def parse_diagnostics(log):
    log.seek(0)
    errors, tail = [], []
    limit = False
    context = None
    for raw in log:
        line = raw.decode("utf-8", errors="replace").strip()
        if not line:
            continue
        limit |= bool(LEAN_MEMORY.search(line))
        if match := LEAN_ERROR.match(line):
            context = []
            if len(errors) < 30:
                errors.append(dict(file=Path(match[1]).name, line=int(match[2]),
                                   column=int(match[3]), message=match[4][:800], context=context))
        elif re.match(r"^.*?\.lean:\d+:\d+:", line):
            context = None
        elif context is not None and len(context) < 10:
            context.append(line[:500])
        tail.append(line[:500])
        tail = tail[-8:]
    return errors, tail, limit


def kernel_oom_pids(started_at, pids):
    """Attribute a kernel OOM only when its log names a sampled group PID."""
    try:
        result = subprocess.run(
            ["journalctl", "-k", f"--since=@{started_at}", "--no-pager", "-n", "100", "-o", "cat"],
            capture_output=True, text=True, timeout=3, check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return []
    if result.returncode:
        return []
    killed = re.findall(r"(?:Out of memory|Memory cgroup out of memory): Killed process (\d+)\b",
                        result.stdout, re.I)
    return sorted({int(pid) for pid in killed} & pids)


def run_direct(fc, command, output, timeout, **context):
    if output.exists() or output.is_symlink():
        raise ValueError(f"diagnostic output is not fresh: {output.name}")
    emit(event="begin", **context, anon_limit_bytes=ANON_LIMIT_BYTES,
         available_floor_bytes=AVAILABLE_FLOOR_BYTES)
    start = time.monotonic()
    started_at = int(time.time())
    guard = None
    peak = minimum_available = None
    sampled = max_members = 0
    with tempfile.TemporaryFile() as log:
        child = subprocess.Popen(command, cwd=fc, stdout=log, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        group_pids = {child.pid}
        try:
            while child.poll() is None:
                anon, available, members, samples = process_memory(child.pid)
                max_members = max(max_members, len(members))
                group_pids.update(members)
                if anon is not None:
                    sampled += samples
                    peak = max(peak or 0, anon)
                minimum_available = min(minimum_available or available, available)
                if available < AVAILABLE_FLOOR_BYTES:
                    guard = "host_mem_available"
                elif anon is not None and anon >= ANON_LIMIT_BYTES:
                    guard = "process_group_anonymous"
                elif time.monotonic()-start > timeout:
                    guard = "deadline"
                if guard:
                    break
                time.sleep(0.5)
        finally:
            if child.poll() is None or guard:
                stop_group(child)
            rc = child.wait()
        errors, tail, lean_limit = parse_diagnostics(log)
    has_output = not output.is_symlink() and output.is_file() and output.stat().st_size > 0
    oom_pids = kernel_oom_pids(started_at, group_pids) if rc and not guard and not lean_limit else []
    if guard:
        outcome = "timeout" if guard == "deadline" else "guard"
    elif rc == 0:
        outcome = "passed" if has_output else "infrastructure"
    elif lean_limit:
        outcome = "lean_memory_limit"
    elif oom_pids:
        outcome = "oom"
    elif errors:
        outcome = "compiler_error"
    elif rc in (-signal.SIGKILL, 128+signal.SIGKILL):
        # A signal alone cannot establish a Linux OOM kill.
        outcome = "killed_unattributed"
    else:
        outcome = "infrastructure"
    emit(event="end", **context, outcome=outcome, returncode=rc, output_olean=has_output,
         guard=guard, kernel_oom_pids=oom_pids, anon_peak_sampled_bytes=peak, host_mem_available_min_bytes=minimum_available,
         proc_memory_samples=sampled, max_group_members=max_members,
         seconds=round(time.monotonic()-start, 3), first_compiler_errors=errors, output_tail=tail)
    return outcome


def run_profile(fc, raw, points, helper, focus_generic=False, milestones=False):
    parent = PARENT.read_bytes()
    if hashlib.sha1(f"blob {len(parent)}\0".encode()+parent).hexdigest() != PARENT_BLOB:
        raise ValueError(f"{PARENT} does not match the fixed prerequisite")
    if not Path("/proc/meminfo").is_file():
        raise ValueError("the direct profiler requires Linux /proc")
    helper.stage_dependencies(fc)
    parent_output = fc/".lake/build/lib/lean"/(PARENT_MODULE.replace(".", "/")+".olean")
    # Only the exact target is removed in this disposable diagnostics checkout.
    parent_output.unlink(missing_ok=True)
    parent_status = run_direct(fc, ["lake", "build", PARENT_MODULE], parent_output, 1200,
                               phase="prerequisite", declaration=None, declaration_line=None)
    if parent_status != "passed":
        emit(event="summary", outcome="prerequisite_failed", observed=parent_status, probes=0)
        return 1

    lines = raw.splitlines(keepends=True)
    with tempfile.TemporaryDirectory(prefix="noe-mixed-profile-", dir=fc) as folder:
        root = Path(folder)
        def probe(checkpoint, sequence, recheck):
            name = f"NoeMixedProbe{sequence:02}"
            path = root/(name+".lean")
            output = root/(name+".olean")
            path.write_bytes(probe_source(lines, checkpoint))
            # Lean's allocator limit triggers on these imports even when
            # physical anonymous use is below 300 MB. Apply the same measured
            # process and host guards used by the prerequisite build.
            command = ["lake", "env", "lean", "-R", str(root),
                       "-o", str(output), str(path)]
            return run_direct(fc, command, output, 300 if b"private theorem lowEdge01 " in raw else 180, sequence=sequence, recheck=recheck,
                              **checkpoint.metadata())

        if milestones:
            last_passed = None
            for sequence, checkpoint in enumerate(points, 1):
                observed = probe(checkpoint, sequence, False)
                if observed != "passed":
                    break
                last_passed = checkpoint.metadata()
            report = dict(outcome="milestones_measured" if observed in BLOCKING | {"passed"} else "infrastructure",
                          last_passing=last_passed, observed=observed, last_probe=checkpoint.metadata(),
                          probes=sequence)
        else:
            search = profile_generic if focus_generic else profile_search
            report = search(points, probe)
    emit(event="summary", **report)
    return 0 if report["outcome"] in {"completed", "bracketed", "bounded_but_unresolved", "milestones_measured"} else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-prefixes", action="store_true", help="offline source and boundary audit")
    parser.add_argument("--focus-generic", action="store_true",
                        help="narrow the previously observed generic guard endpoint (lines 5–1773)")
    parser.add_argument("--milestones", action="store_true", help="measure the prime-list repair and later calculations")
    parser.add_argument("--source", type=Path, default=SOURCE, help="path to exact pinned source copy")
    parser.add_argument("--probe-helper", type=Path,
                        default=Path(__file__).resolve().parent.parent / "profile-lower-lean.py")
    args = parser.parse_args()
    try:
        raw = verified_source(args.source)
        if args.focus_generic and args.milestones:
            raise ValueError("choose one diagnostic mode")
        points = checkpoints(raw, args.focus_generic, args.milestones)
        if args.list_prefixes:
            emit(event="prefixes", declarations=[point.metadata() for point in points])
            return 0
        return run_profile(Path(os.environ["OMA_FC"]).resolve(), raw, points,
                           load_probe_helper(args.probe_helper), args.focus_generic, args.milestones)
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
        emit(event="summary", outcome="infrastructure", reason=str(exc))
        return 1


if __name__ == "__main__":
    sys.exit(main())
