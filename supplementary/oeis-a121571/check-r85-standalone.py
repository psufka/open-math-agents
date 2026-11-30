"""Measure one invocation of the unchanged official proof checker."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile
import time

MARKER = "NOE_R85_STANDALONE "
MANIFEST = "supplementary/oeis-a121571/r85-standalone.json"
REASON = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def classify(verdict, code, inputs):
    if not isinstance(verdict, dict):
        return "infrastructure"
    if any(verdict.get(k) != inputs[k] for k in ("file", "theorem", "target", "prerequisite")):
        return "invalid_receipt"
    if code == 0 and verdict.get("verdict") == "accepted" and verdict.get("reason") == REASON and verdict.get("ok") is True:
        return "accepted"
    if code == 1 and verdict.get("verdict") == "rejected":
        return "rejected"
    if code == 2 and verdict.get("verdict") == "fault":
        return "fault"
    return "infrastructure"


def main():
    inputs = json.loads(Path(MANIFEST).read_text())
    for path, expected in inputs["blobs"].items():
        if blob(Path(path).read_bytes()) != expected:
            raise ValueError(f"Git blob mismatch: {path}")
    if hashlib.sha256(Path(inputs["file"]).read_bytes()).hexdigest() != inputs["sha256"]:
        raise ValueError("Proof SHA-256 mismatch")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != os.environ["GITHUB_SHA"] or os.environ["GITHUB_RUN_ATTEMPT"] != "1":
        raise ValueError("Unexpected run checkout or attempt")
    print(f"Checking {inputs['file']} at {head}, SHA-256 {inputs['sha256']}", flush=True)
    env = os.environ.copy()
    env.pop("CHECK_MEM", None)
    elapsed = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="noe-r85-") as folder:
        output = Path(folder) / "verdict.json"
        code = subprocess.run(["tools/check.sh", inputs["file"], str(output)], env=env).returncode
        try:
            verdict = json.loads(output.read_bytes())
        except (OSError, ValueError):
            verdict = None
    result = classify(verdict, code, inputs)
    row = {k: inputs[k] for k in ("file", "sha256", "theorem", "target", "prerequisite", "parent_blob")}
    row.update(head=head, run=int(os.environ["GITHUB_RUN_ID"]), attempt=1, result=result,
               checker_exit=code, checker_verdict=verdict, seconds=round(time.monotonic() - elapsed, 3),
               peak_child_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024)
    print(MARKER + json.dumps(row, ensure_ascii=True), flush=True)
    return 0 if result == "accepted" else 1


if __name__ == "__main__":
    raise SystemExit(main())
