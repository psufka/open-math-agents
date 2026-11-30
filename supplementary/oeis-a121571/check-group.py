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
                process = subprocess.run(
                    ["tools/check.sh", item["file"], str(verdict_path)],
                    stdout=shell_log, stderr=subprocess.STDOUT, check=False,
                )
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
