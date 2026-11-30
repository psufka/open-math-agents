#!/usr/bin/env python3
"""Sample a Linux checker process tree, using only public Lean source identities."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import time

PROC_ROOT = Path("/proc")
SAMPLE_SECONDS = 2
_PUBLIC_MODULE = re.compile(r"(?:OMAReductions\.R|OMAStatements\.S)_oeis_a121571(?:_[A-Za-z0-9]+)*")
_PUBLIC_SOURCE = re.compile(r"[RS]_oeis_a121571(?:_[A-Za-z0-9]+)*\.lean")
_SUBMISSION = re.compile(r"OMASubmission_\d+\.lean")
_PROGRAMS = frozenset(("lake", "lean", "timeout"))


@dataclass(frozen=True)
class Process:
    parent: int
    comm: str
    pages: int


def parse_stat(line):
    """Read ppid and RSS after the final delimiter of the parenthesized comm."""
    begin, end = line.index("("), line.rindex(")")
    fields = line[end + 1:].split()
    return Process(int(fields[1]), line[begin + 1:end], max(0, int(fields[21])))


def basename(arg):
    return arg.rsplit("/", 1)[-1]


def arguments(path):
    try:
        with path.open("rb") as f:
            raw = f.read(8192)
    except OSError:
        return ()
    # Do not inspect a truncated token. Never emit any argument or path unfiltered.
    return tuple(word.decode("utf-8", "replace") for word in raw.split(b"\0")[:-1])


def source(args):
    for arg in reversed(args):
        filename = basename(arg)
        if _SUBMISSION.fullmatch(filename):
            return filename, None
        directory = arg.rsplit("/", 2)[-2] if "/" in arg else ""
        if _PUBLIC_SOURCE.fullmatch(filename):
            module = ("OMAReductions." if filename.startswith("R_") else "OMAStatements.") + filename[:-5]
            if not directory or module.startswith(directory + "."):
                return filename, module
    return None, None


def identify(args):
    if not args:
        return None
    program = basename(args[0])
    flags = args[1:]
    if program == "timeout" and len(flags) >= 2 and flags[0].isdigit():
        program, flags = basename(flags[1]), flags[2:]
    if program == "lake":
        if flags and flags[0] == "build":
            module = next((arg for arg in flags[1:] if _PUBLIC_MODULE.fullmatch(arg)), None)
            return "dependency_build", module, None, False
        if len(flags) >= 2 and flags[0] == "env" and basename(flags[1]) == "lean":
            filename, _ = source(flags[2:])
            if filename and _SUBMISSION.fullmatch(filename):
                return "submission_compile", None, filename, False
    if program == "lean":
        filename, module = source(flags)
        if filename and _SUBMISSION.fullmatch(filename):
            return "submission_compile", None, filename, True
        if module and any(arg in ("-o", "--output") or arg.startswith("--output=") for arg in flags):
            return "dependency_build", module, filename, True
        return None, None, None, True
    return None


def sample(root_pid, proc_root=PROC_ROOT, page_size=None):
    """Return RSS and a public phase for descendants, or an unavailable snapshot."""
    if page_size is None:
        page_size = os.sysconf("SC_PAGE_SIZE")
    processes, children = {}, {}
    try:
        for entry in Path(proc_root).iterdir():
            if not entry.name.isdecimal():
                continue
            try:
                item = parse_stat((entry / "stat").read_text())
            except (OSError, ValueError, IndexError):
                continue
            pid = int(entry.name)
            processes[pid] = item
            children.setdefault(item.parent, []).append(pid)
    except OSError:
        return {"phase": "unavailable", "module": None, "rss_bytes": None}

    if root_pid not in processes and root_pid not in children:
        return {"phase": "unavailable", "module": None, "rss_bytes": None}

    found, seen, queued = [], set(), [root_pid]
    total = 0
    while queued:
        pid = queued.pop()
        if pid in seen:
            continue
        seen.add(pid)
        queued.extend(children.get(pid, ()))
        item = processes.get(pid)
        if not item:
            continue
        rss = item.pages * page_size
        total += rss
        if item.comm in _PROGRAMS:
            role = identify(arguments(Path(proc_root) / str(pid) / "cmdline"))
            if role:
                found.append((*role, pid, rss))

    build_module = next((m for phase, m, f, lean, _, _ in sorted(found, key=lambda x: x[4])
                         if phase == "dependency_build" and m and not lean), None)
    active = [x for x in found if x[0]]
    priority = {"submission_compile": 2, "dependency_build": 1}
    leader = max(active, default=None, key=lambda x: (priority[x[0]], x[5], bool(x[3]), -x[4]))
    phase = leader[0] if leader else "checker_setup"
    module = (build_module or leader[1]) if phase == "dependency_build" else None
    public = {"phase": phase, "module": module, "rss_bytes": total}
    leans = [x for x in found if x[3] and x[0] in (phase, None)]
    if leans:
        primary = max(leans, key=lambda x: (bool(x[2]), x[5], -x[4]))
        public.update(lean_pid=primary[4], lean_rss_bytes=primary[5], lean_processes=len(leans))
        if primary[2]:
            public.update(lean_source=primary[2], lean_module=primary[1])
    elif leader and leader[2]:
        public["lean_source"] = leader[2]
    return public


def phase_key(observed):
    return tuple(observed.get(k) for k in ("phase", "module", "lean_source", "lean_module"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pid", type=int, help="Root checker PID")
    parser.add_argument("--watch", action="store_true", help="Print public phase changes while the PID exists")
    args = parser.parse_args()
    last = None
    while True:
        state = sample(args.pid)
        key = phase_key(state)
        if key != last:
            print(json.dumps(state, separators=(",", ":")), flush=True)
        if not args.watch or state["phase"] == "unavailable":
            return
        last = key
        time.sleep(SAMPLE_SECONDS)


if __name__ == "__main__":
    main()
