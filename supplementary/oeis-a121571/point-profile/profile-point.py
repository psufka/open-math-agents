"""Measure declaration prefixes of immutable historical Noe sources on Linux."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DECL = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:(?:private|protected|noncomputable|unsafe) )*"
                  r"(?:abbrev|def|theorem|lemma|structure|inductive|instance) ([\w.]+)(?=\s|:|$)")
SCOPE = re.compile(r"^(namespace|section|end)(?: ([\w.]+))?$")
OTHER = re.compile(r"^(?:open\b|set_option\b|attribute\b|variable\b|universe\b|include\b|omit\b|#|@\[)")
BLOCKED = {"oom", "guard", "lean_memory_limit", "compiler_error", "timeout", "killed_unattributed"}
ERR = re.compile(r"^(.*?\.lean):(\d+):(\d+): error(?:\([^)]*\))?:\s*(.*)")

@dataclass(frozen=True)
class Point:
    declaration: str | None
    start: int | None
    stop: int
    close: bytes
    kind: str

    def fields(self):
        return dict(declaration=self.declaration, declaration_line=self.start,
                    source_last_line=self.stop, phase=self.kind)

    def source(self, raw):
        if self.kind == "full_source":
            return raw
        return b"".join(raw.splitlines(keepends=True)[:self.stop]) + self.close


def prefixes(raw, last):
    """Recognize top-level commands in the SHA-pinned source layouts."""
    seen = []
    controls = []
    scopes = []
    comment = 0
    import_end = 0
    for line_no, line in enumerate(raw.decode().splitlines(), 1):
        at_top = comment == 0 and line == line.lstrip()
        code = line.rstrip()
        if at_top:
            if not seen and not controls and code.startswith("import "):
                import_end = line_no
            elif declaration := DECL.match(code):
                name = declaration.group(1)
                qualified = ".".join([n for k, n in scopes if k == "namespace"] + [name])
                controls.append(line_no)
                seen.append((line_no, qualified, tuple(scopes)))
            elif scope := SCOPE.fullmatch(code):
                kind, name = scope.groups()
                controls.append(line_no)
                if kind == "end":
                    if not scopes or (name and scopes[-1][1] != name):
                        raise ValueError(f"mismatched scope closure at line {line_no}: {code}")
                    scopes.pop()
                else:
                    if kind == "namespace" and not name:
                        raise ValueError(f"unnamed namespace at line {line_no}")
                    scopes.append((kind, name))
            elif OTHER.match(code) or code.startswith(("/-", "--")):
                controls.append(line_no)
            elif code and not code.startswith(("and ", "deriving ")):
                raise ValueError(f"unsupported unindented syntax at line {line_no}: {code[:120]}")
        for token in re.finditer(r"/-|-/|--", line):
            if token[0] == "--":
                if not comment:
                    break
                continue
            if token[0] == "/-":
                comment += 1
            elif comment:
                comment -= 1
    if not import_end or scopes or comment or not seen or seen[-1][1] != last:
        raise ValueError("unexpected import/declaration/scope layout")
    lines = raw.splitlines(keepends=True)
    result = [Point(None, None, import_end, b"", "imports")]
    for line, name, during in seen[:-1]:
        stop = next(i for i in controls if i > line) - 1
        while not lines[stop-1].strip():
            stop -= 1
        closes = "".join("end" + (" "+n if n else "") + "\n" for _, n in reversed(during))
        result.append(Point(name, line, stop, closes.encode(), "declaration"))
    line, name, _ = seen[-1]
    result.append(Point(name, line, len(lines), b"", "full_source"))
    assert all(a.stop < b.stop for a, b in zip(result, result[1:]))
    return result


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def profile(case, manifest, row, raw, points):
    if not Path("/proc/meminfo").is_file():
        raise ValueError("physical measurement needs Linux /proc")
    fc = Path(os.environ["OMA_FC"]).resolve()
    head = os.environ["GITHUB_SHA"]
    physical = load("physical", HERE/"physical.py")
    physical.LEAN_ERROR = ERR
    physical.SOURCE = Path(row["file"])
    physical.SOURCE_SHA = row["sha256"]
    physical.PARENT = Path(row["parent"])
    physical.PARENT_BLOB = row["parent_blob"]
    physical.PARENT_MODULE = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", physical.PARENT.stem)
    helper = physical.load_probe_helper(HERE/"profile-lower-lean.py")
    observations = {}

    def emit(**fields):
        print("NOE_POINT_PROFILE " + json.dumps(dict(
            case=case, scope="historical-diagnostic-only", base=manifest["base"], head=head,
            source=row["file"], source_sha256=row["sha256"], parent=row["parent"],
            prerequisite_git_blob=row["parent_blob"], **fields), separators=(",", ":")), flush=True)
        if fields.get("event") == "end" and "sequence" in fields:
            observations[fields["sequence"]] = fields

    physical.emit = emit
    helper.stage_dependencies(fc)
    parent_output = fc/".lake/build/lib/lean"/(physical.PARENT_MODULE.replace(".", "/")+".olean")
    parent_output.unlink(missing_ok=True)
    if physical.run_direct(fc, ["lake", "build", physical.PARENT_MODULE], parent_output, 1200,
                           phase="prerequisite") != "passed":
        emit(event="summary", outcome="prerequisite_failed")
        return 1

    with tempfile.TemporaryDirectory(prefix="noe-points-profile-", dir=fc) as tmp:
        temporary = Path(tmp)
        count = 0

        def probe(index, confirm=False):
            nonlocal count
            count += 1
            point = points[index]
            stem = f"NoePointProbe{count:02}"
            source = temporary/(stem+".lean")
            output = temporary/(stem+".olean")
            content = point.source(raw)
            source.write_bytes(content)
            outcome = physical.run_direct(
                fc, ["lake", "env", "lean", "-R", str(temporary), "-o", str(output), str(source)],
                output, 112, sequence=count, confirm=confirm, **point.fields(),
                measured_sha256=hashlib.sha256(content).hexdigest())
            errors = observations[count]["first_compiler_errors"]
            if outcome == "compiler_error" and any(x["line"] > point.stop for x in errors):
                return "boundary_invalid"
            return outcome

        lo, hi = 0, len(points)-1
        control = probe(lo)
        if control != "passed":
            emit(event="summary", outcome="imports_failed", observed=control, probes=count)
            return 1
        full = probe(hi)
        if full == "passed":
            emit(event="summary", outcome="full_source_compiled", probes=count)
            return 0
        if row.get("first_errors_only") and full == "compiler_error":
            emit(event="summary", outcome="compiler_errors_captured", probes=count,
                 errors=observations[count]["first_compiler_errors"])
            return 0
        if full not in BLOCKED:
            emit(event="summary", outcome="infrastructure", observed=full, probes=count)
            return 1
        failed = full
        while hi-lo > 1 and count < 7:
            mid = (lo+hi)//2
            result = probe(mid)
            if result == "passed":
                lo = mid
            elif result in BLOCKED:
                hi, failed = mid, result
            else:
                emit(event="summary", outcome="unresolved", observed=result, probes=count)
                return 1
        if hi-lo > 1:
            emit(event="summary", outcome="bounded_bracket", passing=points[lo].fields(),
                 blocked=points[hi].fields(), observed=failed, probes=count)
            return 0
        # Capacity can vary across separate processes, so verify the bracket once.
        lo_again, hi_again = "passed", probe(hi, True)
        stable = lo_again == "passed" and hi_again == failed
        emit(event="summary", outcome="bracketed" if stable else "unstable",
             passing=points[lo].fields(), blocked=points[hi].fields(), observed=failed,
             repeated_passing=lo_again, repeated_blocked=hi_again, probes=count)
        return 0 if stable else 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("case")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--list-prefixes", action="store_true")
    args = parser.parse_args()
    manifest = json.loads((HERE/"cases.json").read_bytes())
    row = manifest["cases"][args.case]
    raw = (args.source or Path(row["file"])).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("source does not match the anchored historical SHA-256")
    points = prefixes(raw, row["last"])
    if (points[-1].source(raw) != raw or
        raw.splitlines()[0].decode() != "import OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(row["parent"]).stem)):
        raise ValueError("source final boundary or parent import changed")
    if args.list_prefixes:
        print(json.dumps([p.fields() for p in points], ensure_ascii=False))
        return 0
    return profile(args.case, manifest, row, raw, points)


if __name__ == "__main__":
    raise SystemExit(main())
