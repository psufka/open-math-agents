#!/usr/bin/env python3
"""Clean source replay of a pinned Noe archive on an isolated Linux runner."""
import argparse
from collections import defaultdict, deque
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
from tempfile import mkdtemp
import re
import shutil
import signal
import subprocess
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
import seed_transfer
from zipfile import ZipFile

BUNDLE = '56ee1f28a3a4eb9644b8b84c0cda15b542377f1f135072ee0f11b49298f0b68b'
INNER = '229ce79c93b3b1784bb98cc46a866944ecc68ee4ccb411486b92ca93e402e9f1'
MANIFEST = 'a25b420107a684091247b475870b7da6919f14c918559d5b29daba1f8975961e'
UPSTREAM = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET = ('NoeComplete', 'NoeCertificate.complete')
LOGICAL_LIMIT = 225_000_000_000
FINAL_RESERVE = 680
HOST_FLOOR = 2_000_000_000
BACKING_FLOOR = 12_000_000_000
LOCK_SHA = 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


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
                expensive_syntax = any(marker in source for marker in (b'eval%', b'decide +kernel', b'native_decide'))
                resolved[name] = dict(row, expensive_syntax=expensive_syntax)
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


def classify(row):
    historical = row.get('local_check', {}).get('peak_footprint_bytes')
    if row['name'] == TARGET[0] or historical is not None and historical >= 4_800_000_000:
        return 'serial', 0
    if historical is not None:
        return 'parallel', max(950_000_000, int(1.25 * historical))
    if row['bytes'] <= 18000 and len(row['imports']) <= 8 and not row['expensive_syntax']:
        return 'parallel', 1_300_000_000
    if row['bytes'] > 150000 and row['expensive_syntax']:
        return 'serial', 0
    return 'parallel', 2_900_000_000 if row['expensive_syntax'] else 2_100_000_000


class ReadyGraph:
    """Topological queues with bounded waiting for serial work."""
    def __init__(self, modules, recovered=()):
        recovered=set(recovered)
        self.parents = defaultdict(list)
        self.remaining = {}
        self.parallel = deque()
        self.serial = deque()
        self.retries = deque()
        self.birth = {}
        self.ranks = {}
        for name, row in modules.items():
            if name in recovered:
                continue
            imports = [dep for dep in row['imports'] if dep in modules and dep not in recovered]
            self.remaining[name] = len(imports)
            for dep in imports:
                self.parents[dep].append(name)
            self.ranks[name] = classify(row)
        for name, count in self.remaining.items():
            if count == 0:
                self.ready(name)

    def ready(self, name):
        self.birth[name] = time.monotonic()
        queue = self.parallel if self.ranks[name][0] == 'parallel' else self.serial
        queue.append(name)

    def complete(self, name):
        for depending in self.parents[name]:
            self.remaining[depending] -= 1
            if self.remaining[depending] == 0:
                self.ready(depending)

    def retry(self, name):
        self.ranks[name] = ('serial', 0)
        self.retries.append(name)

    def take(self, running, budget, allow_parallel):
        if self.retries:
            return None if running else self.retries.popleft()
        waiting = self.serial and (not self.parallel or time.monotonic() - self.birth[self.serial[0]] >= 90)
        if waiting:
            return None if running else self.serial.popleft()
        if running and not allow_parallel:
            return None
        if self.parallel:
            if not running or self.ranks[self.parallel[0]][1] <= budget:
                return self.parallel.popleft()
        return self.serial.popleft() if not running and self.serial else None


def memory_events():
    """Read the effective runner cgroup OOM counters, without changing its limits."""
    mount = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::'):
            group = mount / line[3:].lstrip('/')
            break
    else:
        return {}
    counts = {}
    for path in (group, *group.parents):
        if path != mount and mount not in path.parents:
            break
        try:
            row = dict(line.split() for line in (path/'memory.events').read_text().splitlines())
            counts[path] = int(row.get('oom_kill',0))
        except (OSError,ValueError):
            continue
    return counts


def oom_advanced(old, new):
    return any(path in old and value > old[path] for path,value in new.items())


def publish_module(source_obj, destination, rc):
    """Promote a successful private object set before notifying its dependents.

    No workers can read this module until the graph is notified. Individual
    same-volume links are atomic and cannot overwrite; roll back a failed promotion.
    """
    validate_output(rc, source_obj)
    artifacts = sorted(source_obj.parent.glob(source_obj.stem+'.*'))
    allowed = {'.olean','.olean.private','.olean.server','.ir','.ir.sig'}
    files = {}
    for path in artifacts:
        suffix = path.name[len(source_obj.stem):]
        require(path.is_file() and not path.is_symlink() and suffix in allowed,
                f'unexpected compiler artifact: {path.name}')
        require(not (destination.parent/path.name).exists(), f'destination already exists: {path.name}')
        files[path.name] = path.stat().st_size
    suffixes = {n[len(source_obj.stem):] for n in files}
    require(suffixes in ({'.olean'},allowed) and all(size>0 for size in files.values()),
            f'incomplete compiler outputs: {source_obj.stem}')
    destination.parent.mkdir(parents=True,exist_ok=True)
    published = []
    try:
        for path in artifacts:
            target = destination.parent/path.name
            os.link(path,target)
            published.append(target)
    except BaseException:
        for target in published:
            target.unlink(missing_ok=True)
        raise
    return files


def tail(path):
    with path.open('rb') as handle:
        handle.seek(max(0,path.stat().st_size-24000))
        return handle.read().decode(errors='replace')


def compile_one(tool, source, inp, obj, checkout, env, trace):
    obj.parent.mkdir(parents=True,exist_ok=True)
    require(not obj.exists(),f'object output already exists: {obj}')
    with trace.open('xb') as stream:
        return subprocess.Popen([tool,'-j1','--root='+str(source),'-o',str(obj),str(inp)],
            cwd=checkout,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)


def summary(line):
    summary_name=os.getenv('GITHUB_STEP_SUMMARY')
    if summary_name:
        with open(summary_name,'a') as out:
            print(line,file=out)


def replay(modules, checkout, root, objects, backing, workers, seconds, mode, cut, package, expected):
    source, logs = root/'src', root/'logs'
    staging = objects.parent/'staging'
    for path in logs, staging:
        path.mkdir()
    ledger=root/'receipts.jsonl'
    tool = command(['lake','env','which','lean'],checkout)
    version = command([tool,'--version'],checkout)
    toolchain=(checkout/'lean-toolchain').read_text().strip()
    lock=file_digest(checkout/'lake-manifest.json')
    require(toolchain=='leanprover/lean4:v4.33.1' and version==seed_transfer.COMPILER and lock==LOCK_SHA,
            'unexpected Lean toolchain, version or dependency lock')
    binary_hash=file_digest(Path(tool))
    identity=seed_transfer.provenance(os.environ,binary_hash)
    recovered={}
    if mode=='consume':
        recovered=seed_transfer.unpack(package,expected,cut,identity,objects)
        package.unlink()
    else:
        objects.mkdir()
    paths = []
    for item in command(['lake','env','printenv','LEAN_PATH'],checkout).split(os.pathsep):
        require(bool(item),'empty dependency path')
        path=Path(item)
        paths.append((path if path.is_absolute() else checkout/path).resolve())
    for path in paths:
        if path.is_dir():
            for row in modules.values():
                require(not (path/Path(row['relative_file']).with_suffix('.olean')).exists(),
                        f"archive object in dependency path: {row['name']}")
    env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(objects,*paths))), LEAN_NUM_THREADS='1')
    available_start=available()
    write_event(ledger,event='start',bundle=BUNDLE,archive=INNER,manifest=MANIFEST,upstream=UPSTREAM,
        toolchain=toolchain,compiler=version,compiler_sha256=binary_hash,lock_sha256=lock,github_head=os.environ.get('GITHUB_SHA'),
        workflow=identity['workflow'],mode=mode,
        modules=len(modules),workers=workers,cpu=os.cpu_count(),initial_available_bytes=available_start,
        backing_free=shutil.disk_usage(backing).free,btrfs_free=shutil.disk_usage(objects).free)
    done=set(cut) if mode=='consume' else set()
    graph=ReadyGraph(modules,done)
    active={}
    if recovered:
        write_event(ledger,event='validated_seed',modules=len(done),cut=seed_transfer.CUT_PIN,archive_sha256=expected,
                    logical_bytes=sum(size for size,_ in recovered.values()))
    start=time.monotonic()
    deadline=start+seconds
    last_progress=start-300
    peak=0
    min_available=available_start
    logical=sum(size for size,_ in recovered.values())
    totals=defaultdict(int)
    for name,(size,_) in recovered.items():
        totals['.'+name.split('/')[-1].split('.',1)[1]]+=size
    min_free=None
    attempts=defaultdict(int)
    retry_count=0
    max_workers_seen=0
    last_spawn=0.0
    cool_until=0.0
    target_slots=min(workers,os.cpu_count() or 1)
    summary('### Noe full replay\n\nFresh source modules checked on the dedicated compressed volume.\n')

    def sample(limit):
        nonlocal min_available, peak, min_free
        now=time.monotonic()
        free=available()
        rss_now=sum(rss(job['process'].pid) for job in active.values())
        min_available=min(min_available,free)
        peak=max(peak,rss_now)
        require(now<limit,'elapsed replay budget exhausted')
        if free < HOST_FLOOR:
            if min_free is None:
                min_free=now
            require(now-min_free < 6, f'host memory floor: available={free}')
        else:
            min_free=None
        require(shutil.disk_usage(objects).free > 3_000_000_000,'Btrfs volume is close to full')
        require(shutil.disk_usage(backing).free > BACKING_FLOOR,'backing filesystem reserve reached')
        return now,free,rss_now

    def progress(stage,now,free,rss_now):
        data=dict(stage=stage,completed=len(done),modules=len(modules),seconds=round(now-start,1),
            logical_bytes=logical,image_allocated_bytes=backing.stat().st_blocks*512,
            backing_free_bytes=shutil.disk_usage(backing).free,btrfs_free_bytes=shutil.disk_usage(objects).free,
            host_available_bytes=free,sampled_worker_rss_bytes=rss_now,active=list(active),
            target_slots=target_slots,max_workers_seen=max_workers_seen,resource_retries=retry_count)
        write_event(ledger,event='progress',**data)
        print('NOE_FULL_PROGRESS '+json.dumps(data,separators=(',',':')),flush=True)
        summary(f"- {data['seconds']} s · {len(done)}/{len(modules)} modules · "
                f"{logical/1e9:.2f} GB logical · {data['image_allocated_bytes']/1e9:.2f} GB allocated image "
                f"· {data['backing_free_bytes']/1e9:.2f} GB backing free")

    def retry(name, job, reason):
        nonlocal retry_count, cool_until, target_slots
        require(attempts[name] == 1 and retry_count < 96 and job['kind'] == 'parallel',
                f'resource retry unavailable for {name}: {reason}')
        stop(job['process'])
        shutil.rmtree(job['stage'])
        write_event(ledger,event='resource_retry',module=name,reason=reason,attempt=attempts[name],
            elapsed=round(time.monotonic()-job['start'],3))
        retry_count+=1
        cool_until=time.monotonic()+90
        target_slots=max(1,target_slots-1)
        del active[name]
        graph.retry(name)

    try:
        while len(done)<len(modules):
            now,free,sampled=sample(deadline-(FINAL_RESERVE if mode=='consume' else 0))
            new_events=memory_events()
            for name, job in list(active.items()):
                code=job['process'].poll()
                if code is None:
                    continue
                if code == -signal.SIGKILL and oom_advanced(job['mem_events'],new_events):
                    retry(name,job,'cgroup_oom_counter_with_sigkill')
                    continue
                files=publish_module(job['object'],job['destination'],code)
                shutil.rmtree(job['stage'])
                for artifact,size in files.items():
                    ext=artifact[len(job['object'].stem):]
                    totals[ext]+=size
                    logical+=size
                require(logical<=LOGICAL_LIMIT,'logical object budget reached')
                write_event(ledger,event='module',module=name,source=modules[name]['sha256'],
                    elapsed=round(now-job['start'],3),generated_bytes=files,
                    attempt=attempts[name],exit_code=code,promoted=True)
                done.add(name)
                graph.complete(name)
                job['trace'].unlink()
                del active[name]
            if len(active)>1 and free<2_750_000_000:
                victims=[(name,job) for name,job in active.items()
                         if job['kind']=='parallel' and job['process'].poll() is None]
                if victims:
                    name,job=max(victims,key=lambda item:item[1]['start'])
                    retry(name,job,'supervisor_low_host_memory')
            if now>=cool_until and target_slots<min(workers,os.cpu_count() or 1) and free>9_500_000_000:
                if not graph.retries and all(job['kind']=='parallel' for job in active.values()):
                    target_slots+=1
                    cool_until=now+90
            if now-last_progress>=300:
                progress('modules',now,free,sampled)
                last_progress=now
            if len(done)==len(modules):
                break
            unsettled = sum(max(0,job['budget']-rss(job['process'].pid)) for job in active.values())
            budget = free - unsettled - 3_500_000_000
            if len(active)<target_slots and free>=HOST_FLOOR:
                may_pair=(free>=5_500_000_000 and now-last_spawn>=0.32 and
                    all(j['kind']=='parallel' for j in active.values()))
                name=graph.take(active,budget,may_pair)
                if name is not None:
                    row=modules[name]
                    inp=source/row['relative_file']
                    destination=(objects/row['relative_file']).with_suffix('.olean')
                    attempt_dir=Path(mkdtemp(prefix='module-',dir=staging))
                    obj=attempt_dir/destination.name
                    attempts[name]+=1
                    trace=logs/(name+f'.{attempts[name]}.log')
                    process=compile_one(tool,source,inp,obj,checkout,env,trace)
                    kind,reservation=graph.ranks[name]
                    active[name]=dict(process=process,object=obj,destination=destination,stage=attempt_dir,
                        trace=trace,kind=kind,budget=reservation,start=now,mem_events=new_events)
                    max_workers_seen=max(max_workers_seen,len(active))
                    last_spawn=now
            require(bool(active) or free<HOST_FLOOR,'manifest has no ready dependency')
            time.sleep(0.10)
        require(done==set(modules),'incomplete module closure')
        if mode=='produce':
            write_event(ledger,event='seed_complete',cut=seed_transfer.CUT_PIN,modules=len(done),
                        elapsed=round(time.monotonic()-start,3),logical_bytes=logical)
            return seed_transfer.pack(objects,ledger,cut,identity,package)
        progress('audit',*sample(deadline))
        main_decl='NoeCertificate.complete'
        audit=source/'NoeReplayAudit.lean'
        audit.write_text('import NoeComplete\n'
            '#check NoeCertificate.complete\n'
            'example : type_of% @_root_.OMA.S_oeis_a121571.main := NoeCertificate.complete\n'
            '#print axioms NoeCertificate.complete\n')
        audit_out=objects/'NoeReplayAudit.olean'
        trace=logs/'axioms.log'
        process=compile_one(tool,source,audit,audit_out,checkout,env,trace)
        active['NoeReplayAudit']=dict(process=process,object=audit_out,trace=trace,kind='serial',start=time.monotonic())
        last_progress=time.monotonic()
        while process.poll() is None:
            now,free,sampled=sample(deadline)
            if now-last_progress>=300:
                progress('audit',now,free,sampled)
                last_progress=now
            time.sleep(0.35)
        validate_output(process.returncode,audit_out)
        output=trace.read_text()
        print(output,end='',flush=True)
        axioms=validate_axioms(output,main_decl)
        require(set(axioms)==AXIOMS,'complete theorem axioms differ from the archived audit')
        root_obj=(objects/modules[TARGET[0]]['relative_file']).with_suffix('.olean')
        write_event(ledger,event='complete',modules=len(done),target=main_decl,axioms=axioms,
            statement_type_check='example : type_of% @_root_.OMA.S_oeis_a121571.main',
            elapsed=round(time.monotonic()-start,3),output_bytes=dict(totals),
            root_olean_sha256=file_digest(root_obj),audit_olean_sha256=file_digest(audit_out),
            audit_source_sha256=file_digest(audit),audit_log_sha256=file_digest(trace),
            peak_sampled_rss=peak,min_host_available=min_available,
            resource_retries=retry_count,max_workers_seen=max_workers_seen)
        summary('\n**Complete.** The fresh final theorem has the exact original statement type and the pinned axiom set.')
    except BaseException as exc:
        now=time.monotonic()
        write_event(ledger,event='incomplete',detail=str(exc)[:1000],modules=len(done),
            elapsed=round(now-start,3),logical_bytes=logical,active=list(active))
        chunks=[f'{type(exc).__name__}: {exc}\n']
        for name,job in active.items():
            chunks.append(f'\n--- {name} ---\n'+tail(job['trace']))
        (root/'failure.log').write_text(''.join(chunks)[-50000:])
        summary(f'\n**Incomplete.** {len(done)}/{len(modules)} modules. See the failure receipt.')
        raise
    finally:
        for job in active.values():
            stop(job['process'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('bundle','checkout','output','volume','backing'):
        parser.add_argument(name,type=Path)
    parser.add_argument('--workers',type=int,choices=(1,2,3,4),default=4)
    parser.add_argument('--seconds',type=int,default=20000)
    parser.add_argument('--mode',required=True,choices=('produce','consume'))
    parser.add_argument('--cut',required=True,type=Path)
    parser.add_argument('--package',required=True,type=Path)
    parser.add_argument('--digest',default='')
    parser.add_argument('--handoff',type=Path)
    args=parser.parse_args()
    checkout,root=args.checkout.resolve(),args.output.resolve()
    require(command(['git','rev-parse','HEAD'],checkout)==UPSTREAM,'wrong upstream checkout')
    require(FINAL_RESERVE<args.seconds<=20000,'invalid replay duration')
    root.mkdir()
    volume=args.volume.resolve()
    filesystem=command(['findmnt','-n','-M',str(volume),'-o','FSTYPE'],checkout)
    opts=command(['findmnt','-n','-M',str(volume),'-o','OPTIONS'],checkout)
    require(filesystem=='btrfs' and 'compress-force=zstd:3' in opts.split(','),'wrong object store mount')
    require(volume.stat().st_dev!=root.stat().st_dev,'source and object storage must be separate')
    modules=archive_sources(args.bundle,root/'src',[TARGET[0]])
    require(len(modules)==9052 and TARGET[0] in modules,'incorrect full manifest closure')
    cut=seed_transfer.read_cut(args.cut,modules)
    selected={k:v for k,v in modules.items() if k in cut} if args.mode=='produce' else modules
    if args.mode=='produce':
        require(args.handoff is not None,'missing producer handoff')
    else:
        require(seed_transfer.validate_digest(args.digest),'missing authenticated seed digest')
    outcome=replay(selected,checkout,root,volume/'build',args.backing.resolve(),args.workers,args.seconds,
                   args.mode,cut,args.package.resolve(),args.digest)
    if args.mode=='produce':
        require(outcome is not None,'producer did not create a validated seed')
        args.handoff.write_text(json.dumps(outcome)+'\n')


def terminate(signum, _frame):
    raise RuntimeError(f'runner sent signal {signum}')

if __name__=='__main__':
    signal.signal(signal.SIGTERM,terminate)
    main()
