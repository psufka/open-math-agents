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
import subprocess
import sys
import tempfile

PARENT_ID = "oeis-a121571.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1"
SOURCE = Path(f"proofs/{PARENT_ID}.H1.lean")
SOURCE_SHA = "2400a559840d081f63300eafa92426bc032132cec359f67b62efe77c7a3d8620"
PARENT = Path(f"reductions/{PARENT_ID}.lean")
PARENT_BLOB = "3284d85f23b9fd5b45d58709bce439cf0834d09b"
PARENT_MODULE = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT_ID)
MAX_PROBES = 8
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


def checkpoints(raw):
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

    result = [Checkpoint(None, "imports", None, 5)]
    for start, name, enclosing in declarations:
        if name not in SELECTED:
            continue
        if name == "OMA.solution":
            checkpoint = Checkpoint(name, SELECTED[name], start+1, len(lines))
        else:
            stop = next(i for i in range(start+1, len(lines))
                        if DECL.match(lines[i]) or TOP.match(lines[i]))
            while not lines[stop-1].strip():
                stop -= 1
            closing = "".join(f"end {scope_name}\n" for _, scope_name in reversed(enclosing))
            checkpoint = Checkpoint(name, SELECTED[name], start+1, stop, closing.encode())
        result.append(checkpoint)
    if {item.declaration for item in result[1:]} != set(SELECTED):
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
    blocking = {"oom", "compiler_error", "timeout"}
    if upper_result not in blocking:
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
        elif observed in blocking:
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


def load_probe_helper(path):
    spec = importlib.util.spec_from_file_location("noe_lower_probe", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.SOURCE_SHA = SOURCE_SHA
    module.PARENT = PARENT
    module.PARENT_BLOB = PARENT_BLOB
    module.PARENT_MODULE = PARENT_MODULE
    return module


def run_profile(fc, raw, points, helper):
    parent = PARENT.read_bytes()
    if hashlib.sha1(f"blob {len(parent)}\0".encode()+parent).hexdigest() != PARENT_BLOB:
        raise ValueError(f"{PARENT} does not match the fixed prerequisite")
    helper.stage_dependencies(fc)
    context = {"phase": "prerequisite", "declaration": None, "declaration_line": None}

    def forward(**record):
        if record.pop("source_sha256") != SOURCE_SHA:
            raise ValueError("unexpected probe digest")
        if record["event"] == "end":
            record["oom"] = record["outcome"] == "oom"
        emit(**record, **context)

    helper.emit = forward
    if helper.run_capped(fc, "prerequisite", ["lake", "build", PARENT_MODULE], 1200, "parent") != "passed":
        emit(event="summary", outcome="prerequisite_failed", probes=0)
        return 1

    lines = raw.splitlines(keepends=True)
    with tempfile.TemporaryDirectory(prefix="noe-mixed-profile-", dir=fc) as folder:
        def probe(checkpoint, sequence, recheck):
            context.clear()
            context.update(checkpoint.metadata(), recheck=recheck)
            path = Path(folder) / f"Probe{sequence:02}.lean"
            path.write_bytes(probe_source(lines, checkpoint))
            return helper.run_capped(fc, checkpoint.declaration or "imports",
                                     ["lake", "env", "lean", str(path)], 180, sequence)

        report = profile_search(points, probe)
    emit(event="summary", **report)
    return 0 if report["outcome"] in {"completed", "bracketed", "bounded_but_unresolved"} else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-prefixes", action="store_true", help="offline source and boundary audit")
    parser.add_argument("--source", type=Path, default=SOURCE, help="path to exact pinned source copy")
    parser.add_argument("--probe-helper", type=Path,
                        default=Path(__file__).resolve().parent.parent / "profile-lower-lean.py")
    args = parser.parse_args()
    try:
        raw = verified_source(args.source)
        points = checkpoints(raw)
        if args.list_prefixes:
            emit(event="prefixes", declarations=[point.metadata() for point in points])
            return 0
        return run_profile(Path(os.environ["OMA_FC"]).resolve(), raw, points,
                           load_probe_helper(args.probe_helper))
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
        emit(event="summary", outcome="infrastructure", reason=str(exc))
        return 1


if __name__ == "__main__":
    sys.exit(main())
