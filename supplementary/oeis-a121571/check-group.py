#!/usr/bin/env python3
"""Run the project's exact checker on one manifest group of Noe submissions."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


MANIFEST = Path("supplementary/oeis-a121571/count-checks.json")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LOG_LIMIT = 6000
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


def compiler_log_lines(trace):
    in_compiler_output = False
    escapes = {"n": "\n", "r": "\r", "t": "\t", "'": "'", "\\": "\\"}
    trace.seek(0)
    for raw in trace:
        text = raw.decode("utf-8", "replace").rstrip("\r\n")
        if text.startswith("+ LOG="):
            value = text[6:]
            if value.startswith("$'") and value.endswith("'"):
                value = re.sub(r"\\([nrt'\\])", lambda m: escapes[m[1]], value[2:-1])
                yield from value.splitlines()
                in_compiler_output = False
            else:
                in_compiler_output = True
                yield value.removeprefix("'")
        elif text.startswith("+"):
            in_compiler_output = False
        elif in_compiler_output:
            yield text


def report_compiler_errors(trace, item, head):
    errors = {}
    current = None
    location = re.compile(r"OMASubmission_\d+\.lean:(\d+):(\d+): (error(?:\([^)]*\))?:.*)")
    for text in compiler_log_lines(trace):
        match = location.search(text)
        if match:
            key = (int(match[1]),int(match[2]),match[3][:900])
            if key not in errors:
                errors[key] = []
                current = errors[key]
            else:
                current = None
        elif current is not None:
            if len(current) >= 9 or text.startswith("+") or re.search(r"OMASubmission_\d+\.lean:\d+:\d+:",text):
                current = None
            else:
                current.append(text[:450])
    for (line,column,message),context in errors.items():
        detail = {"file":item["file"],"sha256":item["sha256"],"head":head,
                  "line":line,"column":column,"message":message,"context":context}
        print("NOE_LEAN_ERROR "+json.dumps(detail,separators=(",",":")),flush=True)


def run_checker(item, head, verdict_path, shell_log):
    cmd = ["tools/check.sh",item["file"],str(verdict_path)]
    if os.environ.get("NOE_LEAN_DIAGNOSTICS") != "1":
        return subprocess.run(cmd,stdout=shell_log,stderr=subprocess.STDOUT,check=False)
    # Keep the same checker and exit code. Bash's separate trace contains the
    # compiler output before check.sh shortens the diagnostic in verdict.json.
    with tempfile.TemporaryFile() as trace:
        fd = trace.fileno()
        env = dict(os.environ,BASH_XTRACEFD=str(fd))
        result = subprocess.run(["bash","-x",*cmd],stdout=shell_log,stderr=trace,
                                env=env,pass_fds=(fd,),check=False)
        if result.returncode:
            report_compiler_errors(trace,item,head)
        return result


def check_entry(item, head):
    start = time.monotonic()
    item = item if isinstance(item, dict) else {}
    result = {field: item.get(field) for field in REQUIRED}
    result.update(head=head, verdict="fault", reason="", axioms=None, log="", returncode=None)
    try:
        validate_entry(item)
        with tempfile.TemporaryDirectory(prefix="noe-check-") as tmp:
            verdict_path = Path(tmp) / "verdict.json"
            with tempfile.TemporaryFile() as shell_log:
                process = run_checker(item, head, verdict_path, shell_log)
                result["returncode"] = process.returncode
                result["log"] = output_tail(shell_log)
            try:
                checked = json.loads(verdict_path.read_text(encoding="utf-8"))
            except FileNotFoundError:
                raise ValueError(f"checker produced no verdict (exit {process.returncode})") from None
            except (UnicodeError, json.JSONDecodeError):
                raise ValueError(f"checker produced invalid verdict JSON (exit {process.returncode})") from None

        if not isinstance(checked, dict):
            raise ValueError(f"checker verdict was not a JSON object (exit {process.returncode})")
        log = checked.get("log")
        if isinstance(log, str) and log:
            result["log"] = log[-LOG_LIMIT:]
        result["axioms"] = audit_axioms(result["log"], item["theorem"])
        verdict = checked.get("verdict")
        reason = checked.get("reason")
        if verdict != "accepted":
            result["verdict"] = verdict if verdict in ("rejected", "fault") else "fault"
            result["reason"] = reason if isinstance(reason, str) and reason else f"checker reported {verdict!r}"
        elif process.returncode:
            result["reason"] = f"checker reported acceptance but exited {process.returncode}"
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
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        result["reason"] = str(exc)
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
        print("NOE_CHECK " + json.dumps(result, separators=(",", ":")), flush=True)
        failed |= result["verdict"] != "accepted"
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
