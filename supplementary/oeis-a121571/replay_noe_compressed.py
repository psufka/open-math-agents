#!/usr/bin/env python3
"""Clean source replay of a pinned Noe archive on an isolated Linux runner."""
import argparse
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import time
from zipfile import ZipFile

BUNDLE = '56ee1f28a3a4eb9644b8b84c0cda15b542377f1f135072ee0f11b49298f0b68b'
INNER = '229ce79c93b3b1784bb98cc46a866944ecc68ee4ccb411486b92ca93e402e9f1'
MANIFEST = 'a25b420107a684091247b475870b7da6919f14c918559d5b29daba1f8975961e'
UPSTREAM = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = [
    ('TailCore', 'FourthConclusive.Tail.fourth_unbounded_coverage'),
    ('H3TerminalCases.Span160N016', 'FourthTerminalRaw.covered160x16'),
    ('H3FinalNumbers.R150.Tally', 'FourthCase150.counted'),
]
LOGICAL_LIMIT = 10_000_000_000


def digest(data):
    return sha256(data).hexdigest()


def file_digest(path):
    h = sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def archive_sources(bundle, output, targets):
    raw = bundle.read_bytes()
    require(digest(raw) == BUNDLE, 'published bundle hash mismatch')
    with ZipFile(BytesIO(raw)) as outer:
        inner = outer.read('A121571/full-lean.zip')
    require(digest(inner) == INNER, 'inner archive hash mismatch')
    with ZipFile(BytesIO(inner)) as archive:
        manifest = archive.read('manifest.json')
        require(digest(manifest) == MANIFEST, 'manifest hash mismatch')
        spec = json.loads(manifest)
        modules = {r['name']: r for r in spec['modules']}
        require(len(modules) == len(spec['modules']) == 9052, 'wrong module count')
        require(spec['upstream_commit'] == UPSTREAM, 'wrong upstream pin')
        external = set(spec['expected_external_modules'])
        required = set(targets)
        for name, row in reversed(modules.items()):
            if name in required:
                required.update(set(row['imports']) - external)
        seen = set()
        resolved = {}
        for name, row in modules.items():
            rel = PurePosixPath(row['relative_file'])
            require(not rel.is_absolute() and '..' not in rel.parts and
                    rel.as_posix() == name.replace('.', '/') + '.lean', f'invalid module path: {name}')
            require(set(row['imports']) <= seen | external, f'invalid import order: {name}')
            source = archive.read('src/' + rel.as_posix())
            require(len(source) == row['bytes'] and digest(source) == row['sha256'],
                    f'source hash mismatch: {name}')
            if name in required:
                path = output / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(source)
                resolved[name] = row
            seen.add(name)
        require(set(resolved) == required, 'unknown target in closure')
        return resolved


def command(argv, cwd):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()


def available():
    text = Path('/proc/meminfo').read_text()
    return int(re.search(r'(?m)^MemAvailable:\s+(\d+) kB$', text)[1]) * 1024


def rss(pid):
    try:
        text = Path(f'/proc/{pid}/status').read_text()
    except FileNotFoundError:
        return 0
    match = re.search(r'(?m)^VmRSS:\s+(\d+) kB$', text)
    return int(match[1]) * 1024 if match else 0


def stop(process):
    if process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    process.wait()


def write_event(log, **data):
    with log.open('a') as out:
        print(json.dumps(data, sort_keys=True), file=out)


def validate_output(rc, path):
    require(rc == 0 and path.is_file() and path.stat().st_size > 0,
            f'no successful fresh output: rc={rc}, file={path.name}')


def validate_axioms(text, theorem):
    match = re.search(rf"'{re.escape(theorem)}' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text)
    require(match is not None, f'missing axiom report: {theorem}')
    axioms = set(a.strip() for a in (match[1] or '').split(',') if a.strip())
    require(axioms <= AXIOMS, f'unexpected axioms for {theorem}: {sorted(axioms)}')
    return sorted(axioms)


def replay(modules, targets, checkout, root, objects, backing, workers, seconds):
    source = root / 'src'
    logs = root / 'logs'
    for path in (objects, logs):
        path.mkdir()
    ledger = root / 'receipts.jsonl'
    tool = command(['lake', 'env', 'which', 'lean'], checkout)
    version = command([tool, '--version'], checkout)
    toolchain = (checkout / 'lean-toolchain').read_text().strip()
    require(toolchain == 'leanprover/lean4:v4.33.1' and
            re.search(r'\bversion 4\.33\.1\b', version), 'unexpected Lean version')
    base = command(['lake', 'env', 'printenv', 'LEAN_PATH'], checkout)
    for location in base.split(os.pathsep):
        path = Path(location)
        if not path.is_absolute():
            path = checkout / path
        if path.is_dir():
            for row in modules.values():
                rel = Path(row['relative_file']).with_suffix('.olean')
                require(not (path / rel).exists(), f'archive object in base Lean path: {rel}')
    env = dict(os.environ, LEAN_PATH=f'{objects}{os.pathsep}{base}', LEAN_NUM_THREADS='1')
    write_event(ledger, event='start', bundle=BUNDLE, archive=INNER, manifest=MANIFEST,
                upstream=UPSTREAM, toolchain=toolchain, compiler=version,
                lock_sha256=digest((checkout/'lake-manifest.json').read_bytes()),
                modules=len(modules), object_store=str(objects),
                btrfs_free=shutil.disk_usage(objects).free, backing_free=shutil.disk_usage(backing).free,
                github_head=os.environ.get('GITHUB_SHA'))
    pending = dict(modules)
    active = {}
    done = set()
    deadline = time.monotonic() + seconds
    external = set(dep for row in modules.values() for dep in row['imports'] if dep not in modules)
    memory_peak = 0
    min_available = available()
    start = time.monotonic()
    logical_bytes = 0
    try:
        while pending or active:
            require(time.monotonic() < deadline, 'replay deadline reached')
            free = available()
            min_available = min(free, min_available)
            sampled = sum(rss(job['process'].pid) for job in active.values())
            memory_peak = max(memory_peak, sampled)
            require(free >= 2_000_000_000 and sampled < 11_000_000_000,
                    f'memory guard: available={free} worker_rss={sampled}')
            require(shutil.disk_usage(objects).free > 1_000_000_000, 'Btrfs space guard')
            require(shutil.disk_usage(backing).free > 10_000_000_000, 'backing space guard')
            for name, job in list(active.items()):
                process = job['process']
                rc = process.poll()
                if rc is None:
                    continue
                obj = job['object']
                try:
                    validate_output(rc, obj)
                except RuntimeError:
                    with job['log'].open('rb') as trace:
                        trace.seek(max(0, Path(trace.name).stat().st_size - 16000))
                        print(trace.read().decode(errors='replace'), flush=True)
                    raise
                outputs = [file for file in sorted(obj.parent.glob(obj.stem + '.*')) if file.is_file()]
                logical_bytes += sum(file.stat().st_size for file in outputs)
                require(logical_bytes <= LOGICAL_LIMIT, 'logical object budget reached')
                artifacts = {file.name: file_digest(file) for file in outputs}
                write_event(ledger, event='module', module=name, source=modules[name]['sha256'],
                            elapsed=round(time.monotonic() - job['started'], 3), hashes=artifacts)
                done.add(name)
                del active[name]
                if len(done) % 25 == 0:
                    print(f'Replayed {len(done)}/{len(modules)} source modules', flush=True)
            for name, row in list(pending.items()):
                if len(active) >= workers:
                    break
                if not set(row['imports']) <= done | external:
                    continue
                footprint = row.get('local_check', {}).get('peak_footprint_bytes')
                # Parallelize only pairs of previously sampled small modules.
                light = footprint is not None and footprint < 1_000_000_000
                if active and (free < 9_000_000_000 or not light or
                               not all(j['light'] for j in active.values())):
                    break
                inp = source / row['relative_file']
                obj = (objects / row['relative_file']).with_suffix('.olean')
                obj.parent.mkdir(parents=True, exist_ok=True)
                trace = logs / (name+'.log')
                with trace.open('xb') as stream:
                    process = subprocess.Popen([tool, '-j1', '--root='+str(source), '-o',
                                                str(obj), str(inp)], cwd=checkout, env=env,
                                               stdout=stream, stderr=subprocess.STDOUT,
                                               start_new_session=True)
                    # Popen duplicates the descriptor before this parent closes it.
                active[name] = dict(process=process, object=obj, log=trace,
                                    started=time.monotonic(), light=light)
                del pending[name]
            require(active or not pending, 'no ready module')
            if active:
                time.sleep(0.25 if all(j['light'] for j in active.values()) else 0.5)
        require(set(modules) == done, 'missing replayed modules')
        audit = source / 'NoeReplayAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name, _ in targets) +
                         '\n'.join(f'#check {decl}\n#print axioms {decl}' for _, decl in targets)+'\n')
        audit_out = objects / 'NoeReplayAudit.olean'
        with (logs / 'axioms.log').open('xb') as stream:
            process = subprocess.Popen([tool, '-j1', '--root='+str(source), '-o',
                                        str(audit_out), str(audit)], cwd=checkout, env=env,
                                       stdout=stream, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                while process.poll() is None:
                    free = available()
                    sampled = rss(process.pid)
                    memory_peak = max(memory_peak, sampled)
                    min_available = min(min_available, free)
                    require(time.monotonic() < deadline and free >= 2_000_000_000 and
                            sampled < 11_000_000_000, 'target audit resource guard')
                    time.sleep(0.5)
            finally:
                stop(process)
        validate_output(process.returncode, audit_out)
        output = (logs / 'axioms.log').read_text()
        print(output, end='', flush=True)
        axioms = {decl: validate_axioms(output, decl) for _, decl in targets}
        if 'NoeCertificate.complete' in axioms:
            require(set(axioms['NoeCertificate.complete']) == AXIOMS,
                    'complete theorem axioms differ from the archived audit')
        require(logical_bytes + sum(f.stat().st_size for f in objects.glob('NoeReplayAudit.*'))
                <= LOGICAL_LIMIT, 'logical object budget reached at audit')
        by_extension = defaultdict(int)
        for file in objects.rglob('*'):
            if file.is_file():
                by_extension[file.suffix] += file.stat().st_size
        write_event(ledger, event='complete', modules=len(done), targets=axioms,
                    elapsed=round(time.monotonic() - start, 3), output_bytes=dict(by_extension),
                    peak_sampled_rss=memory_peak, min_host_available=min_available)
    finally:
        for job in active.values():
            stop(job['process'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bundle', type=Path)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('volume', type=Path)
    parser.add_argument('backing', type=Path)
    parser.add_argument('--workers', type=int, choices=(1, 2), default=1)
    parser.add_argument('--seconds', type=int, default=1500)
    args = parser.parse_args()
    checkout, root = args.checkout.resolve(), args.output.resolve()
    require(command(['git', 'rev-parse', 'HEAD'], checkout) == UPSTREAM, 'wrong upstream checkout')
    require(args.seconds > 0, 'nonpositive deadline')
    root.mkdir()
    targets = TARGETS
    volume = args.volume.resolve()
    filesystem = command(['findmnt', '-n', '-M', str(volume), '-o', 'FSTYPE'], checkout)
    mount_opts = command(['findmnt', '-n', '-M', str(volume), '-o', 'OPTIONS'], checkout)
    require(filesystem == 'btrfs' and 'compress-force=zstd:3' in mount_opts.split(','),
            'expected the dedicated Btrfs zstd:3 mount')
    require(volume.stat().st_dev != root.stat().st_dev, 'source/log and object storage must be separate')
    modules = archive_sources(args.bundle, root/'src', [name for name, _ in targets])
    require(len(modules) == 301, 'wrong compressed pilot closure')
    print(f'Compressed pilot: {len(modules)} source modules; {args.workers} worker limit', flush=True)
    try:
        replay(modules, targets, checkout, root, volume/'build', args.backing.resolve(), args.workers, args.seconds)
    except Exception as exc:
        write_event(root/'receipts.jsonl', event='incomplete', detail=str(exc)[:1000])
        raise


if __name__ == '__main__':
    main()
