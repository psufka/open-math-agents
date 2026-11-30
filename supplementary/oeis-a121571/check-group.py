#!/usr/bin/env python3
"""Run the project's exact checker on one manifest group of Noe submissions."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time


MANIFEST = Path("supplementary/oeis-a121571/count-checks.json")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LOG_LIMIT = 6000
MEMORY_LIMIT = 7_000_000_000
PROGRESS_SECONDS = 20
PROC_ROOT = Path("/proc")
CGROUP_ROOT = Path("/sys/fs/cgroup")
REQUIRED = ("file", "sha256", "parent", "parent_blob", "target", "theorem")


def sha256_file(path):
    with path.open("rb") as stream:
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(64 * 1024), b""):
            digest.update(chunk)
        return digest.hexdigest()


def local_git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def audit_axioms(log, theorem):
    name = re.escape(theorem)
    reports = re.findall(rf"'{name}' depends on axioms: \[([^\]]*)\]", log)
    zero = re.search(rf"'{name}' does not depend on any axioms", log)
    if not (reports or zero):
        return None
    return sorted({axiom.strip() for report in reports for axiom in report.split(",") if axiom.strip()})


def validate_entry(item):
    for field in REQUIRED:
        if not isinstance(item.get(field), str) or not item[field]:
            raise ValueError(f"manifest row requires {field}")
    if not re.fullmatch(r"(?:proofs|reductions)/[A-Za-z0-9_.-]+\.lean", item["file"]):
        raise ValueError("manifest file must be a canonical Lean source path")
    if not re.fullmatch(r"reductions/[A-Za-z0-9_.-]+\.lean", item["parent"]):
        raise ValueError("manifest parent must be a canonical reduction path")
    if not re.fullmatch(r"[0-9a-f]{64}", item["sha256"]):
        raise ValueError("manifest source SHA-256 is invalid")
    if not re.fullmatch(r"[0-9a-f]{40}", item["parent_blob"]):
        raise ValueError("manifest prerequisite Git blob is invalid")
    source, parent = Path(item["file"]), Path(item["parent"])
    for path in (source, parent):
        if not path.is_file() or not path.resolve().is_relative_to(Path.cwd()):
            raise ValueError(f"missing or invalid project path: {path}")
    if sha256_file(source) != item["sha256"]:
        raise ValueError("source SHA-256 differs from manifest")
    if local_git("hash-object", "--no-filters", "--", str(parent)) != item["parent_blob"]:
        raise ValueError("prerequisite Git blob differs from manifest")


def output_tail(stream):
    stream.seek(0, os.SEEK_END)
    stream.seek(max(0, stream.tell() - LOG_LIMIT))
    return stream.read().decode("utf-8", errors="replace")


def process_tree_rss(root_pid, proc_root=PROC_ROOT, page_size=None):
    """Sum Linux RSS pages for the checker and descendants across process groups."""
    if page_size is None:
        page_size = os.sysconf("SC_PAGE_SIZE")
    pages = {}
    children = {}
    try:
        for entry in proc_root.iterdir():
            if not entry.name.isdecimal():
                continue
            try:
                # comm can contain spaces and parentheses. All fields after
                # its final ')' are unambiguous.
                tail = (entry / "stat").read_text().rsplit(")", 1)[1].split()
                pid, parent = int(entry.name), int(tail[1])
                pages[pid] = max(0, int(tail[21]))
                children.setdefault(parent, []).append(pid)
            except (OSError, ValueError, IndexError):
                continue
    except OSError:
        return None
    if root_pid not in pages and root_pid not in children:
        return None
    total, seen, pending = 0, set(), [root_pid]
    while pending:
        pid = pending.pop()
        if pid not in seen:
            seen.add(pid)
            total += pages.get(pid, 0)
            pending.extend(children.get(pid, ()))
    return total * page_size


def available_memory(proc_root=PROC_ROOT):
    try:
        for line in (proc_root / "meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def emit(marker, record):
    print(marker + " " + json.dumps(record, separators=(",", ":")), flush=True)


def current_cgroup():
    for line in (PROC_ROOT / "self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            return CGROUP_ROOT / line[3:].lstrip("/")
    raise OSError("no Linux cgroup v2 membership")


def cgroup_parent():
    delegated = os.environ.get("NOE_CGROUP_PARENT")
    return Path(delegated) if delegated else current_cgroup()


def isolated_cap(group, page_size=None):
    """Return the effective service limit, allowing Linux allocation rounding."""
    if page_size is None:
        page_size = os.sysconf("SC_PAGE_SIZE")
    try:
        limit = int((group / "memory.max").read_text())
        swap = int((group / "memory.swap.max").read_text())
    except (OSError, ValueError):
        return None
    return limit if 0 <= MEMORY_LIMIT - limit < page_size and swap == 0 else None


@contextmanager
def owned_cgroup():
    group = None
    try:
        parent = cgroup_parent().resolve()
        if not parent.is_relative_to(CGROUP_ROOT.resolve()):
            raise OSError("delegated cgroup is outside the cgroup v2 mount")
        group = Path(tempfile.mkdtemp(prefix="noe-check-", dir=parent))
        (group / "memory.max").write_text(str(MEMORY_LIMIT))
        (group / "memory.swap.max").write_text("0")
        try:
            (group / "memory.oom.group").write_text("1")
        except OSError:
            pass
    except OSError as exc:
        if group is not None:
            try:
                group.rmdir()
            except OSError:
                pass
        yield None, str(exc)
        return
    try:
        yield group, None
    finally:
        try:
            group.rmdir()
        except OSError:
            # This group is unique to this checker. Reap descendants left
            # behind by an interrupted shell without touching other groups.
            try:
                (group / "cgroup.kill").write_text("1")
                group.rmdir()
            except OSError:
                pass


def resource_evidence(group, filenames=("memory.current", "memory.events", "memory.peak", "memory.swap.peak")):
    evidence = {}
    for filename in filenames:
        try:
            content = (group / filename).read_text().strip()
            if filename.endswith(".events"):
                evidence[filename] = {key: int(value) for key, value in
                                      (line.split() for line in content.splitlines())}
            else:
                evidence[filename] = int(content)
        except (OSError, ValueError):
            continue
    return evidence


class CheckerInterrupted(InterruptedError):
    pass


def stop_on_sigterm(signum, frame):
    raise CheckerInterrupted("runner received SIGTERM during the checker")


def monitor_checker(item, head, verdict_path, output):
    cmd = ["tools/check.sh", item["file"], str(verdict_path)]
    start = time.monotonic()
    identity = {key: item[key] for key in ("file", "sha256")}
    identity["head"] = head
    with owned_cgroup() as (group, unavailable):
        attach = None
        if group:
            def attach():
                (group / "cgroup.procs").write_text(str(os.getpid()))
        try:
            checker = subprocess.Popen(cmd, stdout=output, stderr=subprocess.STDOUT,
                                       start_new_session=True, preexec_fn=attach)
        except subprocess.SubprocessError as exc:
            if group is None:
                raise
            # An attachment failure occurs before exec. Start exactly once
            # without the cgroup and record that the limit is unavailable.
            unavailable = f"could not attach to delegated cgroup: {exc}"
            group = None
            checker = subprocess.Popen(cmd, stdout=output, stderr=subprocess.STDOUT,
                                       start_new_session=True)

        evidence_group = group
        memory_max = MEMORY_LIMIT if group else None
        mode = "cgroup_v2" if group else "measurement_only"
        if group is None and os.environ.get("NOE_ISOLATED_SERVICE") == "1":
            try:
                parent = current_cgroup()
                limit = isolated_cap(parent)
                if limit is not None:
                    evidence_group, mode, unavailable = parent, "isolated_systemd_service", None
                    memory_max = limit
            except OSError:
                pass

        def resources():
            evidence = {"mode": mode, "sampled_peak_tree_rss_bytes": peak_rss,
                        "memory_max_bytes": memory_max, "swap_max_bytes": 0 if evidence_group else None,
                        "limit_unavailable": unavailable}
            if evidence_group:
                evidence.update(resource_evidence(evidence_group))
            return evidence

        def progress(seconds, rss, **extra):
            memory = resource_evidence(evidence_group, ("memory.current", "memory.peak")) if evidence_group else {}
            emit("NOE_PROGRESS", {**identity, "seconds": seconds, "pid": checker.pid, "rss_bytes": rss,
                 "available_bytes": available_memory(), "mode": mode, **memory, **extra})

        peak_rss = process_tree_rss(checker.pid)
        progress(0, peak_rss, memory_max_bytes=memory_max,
                 swap_max_bytes=0 if evidence_group else None, limit_unavailable=unavailable)
        previous_handler = signal.signal(signal.SIGTERM, stop_on_sigterm)
        try:
            while True:
                try:
                    checker.wait(timeout=PROGRESS_SECONDS)
                    break
                except subprocess.TimeoutExpired:
                    rss = process_tree_rss(checker.pid)
                    if rss is not None:
                        peak_rss = max(peak_rss or 0, rss)
                    progress(round(time.monotonic()-start, 3), rss)
        except BaseException as exc:
            if isinstance(exc, CheckerInterrupted):
                exc.resources = resources()
                progress(round(time.monotonic()-start, 3), process_tree_rss(checker.pid),
                         event="runner_signal", resources=exc.resources)
            try:
                os.killpg(checker.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            checker.wait()
            raise
        finally:
            signal.signal(signal.SIGTERM, previous_handler)

        return checker.returncode, resources()


def check_entry(item, head):
    start = time.monotonic()
    item = item if isinstance(item, dict) else {}
    result = {field: item.get(field) for field in REQUIRED}
    result.update(head=head, verdict="fault", reason="", axioms=None, log="", returncode=None)
    try:
        validate_entry(item)
        emit("NOE_BEGIN", {key: result[key] for key in ("file", "sha256", "head")})
        with tempfile.TemporaryDirectory(prefix="noe-check-") as tmp:
            verdict_path = Path(tmp) / "verdict.json"
            with tempfile.TemporaryFile() as shell_log:
                code, evidence = monitor_checker(item, head, verdict_path, shell_log)
                result["returncode"] = code
                result["resources"] = evidence
                result["log"] = output_tail(shell_log)
            events = evidence.get("memory.events", {})
            if events.get("oom_kill", 0) or events.get("oom_group_kill", 0):
                result["failure_kind"] = "resource_limit"
            try:
                checked = json.loads(verdict_path.read_text(encoding="utf-8"))
            except FileNotFoundError:
                raise ValueError(f"checker produced no verdict (exit {code})") from None
            except (UnicodeError, json.JSONDecodeError):
                raise ValueError(f"checker produced invalid verdict JSON (exit {code})") from None

        if not isinstance(checked, dict):
            raise ValueError(f"checker verdict was not a JSON object (exit {code})")
        log = checked.get("log")
        if isinstance(log, str) and log:
            result["log"] = log[-LOG_LIMIT:]
        result["axioms"] = audit_axioms(result["log"], item["theorem"])
        verdict = checked.get("verdict")
        reason = checked.get("reason")
        if result.get("failure_kind") == "resource_limit":
            result["checker_verdict"] = verdict
            result["checker_reason"] = reason
        elif verdict != "accepted":
            result["verdict"] = verdict if verdict in ("rejected", "fault") else "fault"
            result["reason"] = reason if isinstance(reason, str) and reason else f"checker reported {verdict!r}"
        elif code:
            result["reason"] = f"checker reported acceptance but exited {code}"
        elif any(checked.get(field) != item[field] for field in ("file", "target", "theorem")):
            result["reason"] = "checker accepted a different file, target, or theorem"
        elif result["axioms"] is None:
            result["reason"] = "accepted verdict is missing the exact theorem's axiom report"
        elif set(result["axioms"]) - ALLOWED_AXIOMS:
            forbidden = sorted(set(result["axioms"]) - ALLOWED_AXIOMS)
            result["reason"] = "uses forbidden axioms: " + ", ".join(forbidden)
        else:
            result["verdict"] = "accepted"
            result["reason"] = reason if isinstance(reason, str) and reason else "kernel accepted"
    except CheckerInterrupted as exc:
        result["failure_kind"] = "runner_signal"
        result["reason"] = str(exc)
        if hasattr(exc, "resources"):
            result["resources"] = exc.resources
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        result["reason"] = str(exc)
    if result.get("failure_kind") == "resource_limit":
        result["reason"] = "owned checker cgroup recorded a memory-limit OOM kill"
    result["log"] = result["log"][-LOG_LIMIT:]
    result["seconds"] = round(time.monotonic() - start, 3)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group")
    args = parser.parse_args()
    try:
        manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        items = manifest["groups"][args.group]
        if not isinstance(items, list) or not items:
            raise ValueError("manifest group must contain at least one row")
        head = local_git("rev-parse", "HEAD")
        stated_head = os.environ.get("GITHUB_SHA")
        if stated_head and stated_head != head:
            raise ValueError("GITHUB_SHA does not match the checked-out HEAD")
    except (KeyError, TypeError, OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"Cannot start group {args.group!r}: {exc}", file=sys.stderr)
        return 1

    failed = False
    for item in items:
        result = check_entry(item, head)
        emit("NOE_CHECK", result)
        failed |= result["verdict"] != "accepted"
        if result.get("failure_kind") == "runner_signal":
            break
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
