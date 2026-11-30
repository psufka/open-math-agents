"""Authenticated, bounded same-run transport for one source-built Noe cut."""
from hashlib import sha256
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import subprocess
import tarfile
from tempfile import mkdtemp

LIMIT = 3_500_000_000
LOGICAL_LIMIT = 12_000_000_000
MANIFEST_LIMIT = 12_000_000
CUT_FILE = '53afaaff4242517326be374bab617cb178c138c382028bb0e976d05214595d5e'
CUT_PIN = '1b613abdfd69fa592d161a55f8ae7f04757df45265f3e190b803cab5072f8a27'
ARCHIVE_MANIFEST = 'a25b420107a684091247b475870b7da6919f14c918559d5b29daba1f8975961e'
LEGACY = ('.olean',)
MODULE = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
BUNDLE = '56ee1f28a3a4eb9644b8b84c0cda15b542377f1f135072ee0f11b49298f0b68b'
INNER = '229ce79c93b3b1784bb98cc46a866944ecc68ee4ccb411486b92ca93e402e9f1'
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
LOCK = 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
COMPILER = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
METADATA = 'seed-provenance.json'
LEDGER = 'producer-receipts.jsonl'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def strict_json(raw):
    def unique(pairs):
        result={}
        for key,value in pairs:
            require(key not in result,'duplicate JSON member: '+key)
            result[key]=value
        return result
    return json.loads(raw,object_pairs_hook=unique)


def digest_file(path):
    h = sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()


def validate_digest(value):
    return isinstance(value,str) and re.fullmatch(r'[0-9a-f]{64}',value) is not None


def read_cut(path, archive):
    raw=path.read_bytes()
    require(sha256(raw).hexdigest()==CUT_FILE,'cut envelope hash mismatch')
    spec=strict_json(raw)
    require(spec['manifest_sha256']==ARCHIVE_MANIFEST and spec['cut_sha256']==CUT_PIN,
            'cut identity mismatch')
    module_rows=spec['modules']
    cut={n:(source,mode) for n,source,mode in module_rows}
    require(len(cut)==len(module_rows)==1493 and len(archive)==9052,'cut module count mismatch')
    require(sha256(''.join(f'{n} {cut[n][0]}\n' for n in sorted(cut)).encode()).hexdigest()==CUT_PIN,
            'cut source digest mismatch')
    for name,(source,mode) in cut.items():
        require(name in archive and archive[name]['sha256']==source and type(mode) is bool,
                f'cut source mismatch: {name}')
        require(all(dep in cut or dep not in archive for dep in archive[name]['imports']),
                f'incomplete prerequisite set: {name}')
    return cut


def workflow_identity(environ):
    values={k:environ.get(k,'') for k in ('GITHUB_REPOSITORY','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA',
                                         'GITHUB_WORKFLOW_REF','GITHUB_WORKFLOW_SHA')}
    require(values['GITHUB_REPOSITORY']=='psufka/open-math-agents','unexpected workflow repository')
    require(values['GITHUB_WORKFLOW_REF']== 'psufka/open-math-agents/.github/workflows/noe-compressed-replay.yml@refs/heads/codex/noe-compressed-replay',
            'unexpected workflow ref')
    require(re.fullmatch(r'[0-9]+',values['GITHUB_RUN_ID']) and re.fullmatch(r'[0-9]+',values['GITHUB_RUN_ATTEMPT']),
            'missing workflow run identity')
    require(re.fullmatch(r'[0-9a-f]{40}', values['GITHUB_SHA']) and
            values['GITHUB_WORKFLOW_SHA']==values['GITHUB_SHA'],'workflow source does not match the checked-out head')
    return values


def provenance(environ, tool_binary):
    require(validate_digest(tool_binary),'missing compiler executable digest')
    return dict(workflow=workflow_identity(environ), bundle=BUNDLE, inner=INNER, manifest=ARCHIVE_MANIFEST,
                cut=CUT_PIN, formal_conjectures=FC, dependencies=LOCK, compiler=COMPILER,
                compiler_sha256=tool_binary)


def object_names(name, module_mode):
    require(re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',name),f'invalid module name: {name}')
    stem=name.replace('.','/')
    return {stem+ext for ext in (MODULE if module_mode else LEGACY)}


def validate_ledger(raw, cut, who):
    require(len(raw)<=MANIFEST_LIMIT,'producer receipt too large')
    start=None
    endpoint=None
    runs={}
    retries=set()
    for line in raw.splitlines():
        r=strict_json(line)
        if r['event']=='start':
            require(start is None and not runs,'duplicate producer start')
            start=r
        elif r['event']=='module':
            name=r['module']
            require(start is not None and endpoint is None and name in cut and name not in runs,
                    f'wrong or duplicate completed module: {name}')
            source,mode=cut[name]
            require(r['source']==source and type(r['attempt']) is int and r['attempt']==(2 if name in retries else 1)
                    and type(r['exit_code']) is int and r['exit_code']==0 and r['promoted'] is True,
                    f'unverified producer module: {name}')
            expected={PurePosixPath(f).name for f in object_names(name,mode)}
            require(set(r['generated_bytes'])==expected and
                    all(type(n) is int and n>0 for n in r['generated_bytes'].values()),
                    f'incomplete sidecars: {name}')
            runs[name]=r
        elif r['event']=='seed_complete':
            require(endpoint is None,'duplicate producer completion')
            endpoint=r
        elif r['event']=='resource_retry':
            name=r['module']
            require(start is not None and endpoint is None and name in cut and name not in runs
                    and name not in retries and r['attempt']==1
                    and r['reason'] in ('cgroup_oom_counter_with_sigkill','supervisor_low_host_memory'),
                    'invalid producer retry')
            retries.add(name)
        elif r['event']=='progress':
            require(start is not None and endpoint is None,'invalid event order')
        else:
            raise RuntimeError('unexpected producer receipt event: '+str(r['event']))
    require(start is not None and endpoint is not None and set(runs)==set(cut),'incomplete producer replay')
    for field, value in (('bundle',BUNDLE),('archive',INNER),('manifest',ARCHIVE_MANIFEST),('upstream',FC),
                         ('lock_sha256',LOCK),('compiler',COMPILER),('github_head',who['workflow']['GITHUB_SHA']),
                         ('compiler_sha256',who['compiler_sha256'])):
        require(start[field]==value,'producer ledger provenance mismatch: '+field)
    require(endpoint['modules']==len(cut) and endpoint['cut']==CUT_PIN and start['modules']==len(cut),
            'producer completion does not match the cut')
    return runs


def make_metadata(objects, ledger, cut, who):
    runs=validate_ledger(ledger,cut,who)
    files={}
    for name,(_,mode) in cut.items():
        for rel in sorted(object_names(name,mode)):
            path=objects/rel
            expect=runs[name]['generated_bytes'][path.name]
            require(path.is_file() and not path.is_symlink() and path.stat().st_size==expect,
                    f'producer object does not match its success receipt: {rel}')
            files[rel]=[expect,digest_file(path)]
    require(sum(size for size,_ in files.values())<=LOGICAL_LIMIT,'producer logical transfer ceiling reached')
    actual={f.relative_to(objects).as_posix() for f in objects.rglob('*') if not f.is_dir()}
    require(actual==files.keys(),'unexpected producer outputs outside the cut')
    return dict(provenance=who,ledger_sha256=sha256(ledger).hexdigest(),objects=files)


def entry(archive,name,size,file):
    info=tarfile.TarInfo(name)
    info.size=size
    info.mode=0o600
    archive.addfile(info,file)


def emit_tar(stream,objects,metadata,ledger):
    raw=json.dumps(metadata,sort_keys=True,separators=(',',':')).encode()
    require(len(raw)<=MANIFEST_LIMIT,'provenance envelope too large')
    with tarfile.open(fileobj=stream,mode='w|') as out:
        entry(out,METADATA,len(raw),io.BytesIO(raw))
        entry(out,LEDGER,len(ledger),io.BytesIO(ledger))
        for name,(size,_) in sorted(metadata['objects'].items()):
            with (objects/name).open('rb') as file:
                entry(out,name,size,file)


def enforce_size_limit():
    resource.setrlimit(resource.RLIMIT_FSIZE,(LIMIT,LIMIT))


def pack(objects,ledger_path,cut,who,destination):
    require(not destination.exists(),'seed archive already exists')
    ledger=ledger_path.read_bytes()
    metadata=make_metadata(objects,ledger,cut,who)
    partial=destination.with_suffix('.partial')
    try:
        with partial.open('xb') as output:
            zstd=subprocess.Popen(['zstd','-q','-3','-T2','-c'],stdin=subprocess.PIPE,stdout=output,
                                  preexec_fn=enforce_size_limit)
            try:
                with zstd.stdin as stream:
                    emit_tar(stream,objects,metadata,ledger)
                require(zstd.wait()==0,'compression failed or the 3.5 GB transfer ceiling was reached')
            finally:
                if zstd.poll() is None:
                    zstd.kill()
                    zstd.wait()
        require(0<partial.stat().st_size<=LIMIT,'compressed size ceiling reached')
        partial.replace(destination)
    finally:
        partial.unlink(missing_ok=True)
    return dict(size=destination.stat().st_size,sha256=digest_file(destination))


def read_member(archive,expected,limit):
    level=archive.next()
    require(level is not None and level.name==expected and level.type==tarfile.REGTYPE and 0<level.size<=limit,
            f'invalid transfer member: {expected}')
    return archive.extractfile(level).read()


def restore_tar(stream,cut,who,temporary):
    permitted={rel for n,(_,mode) in cut.items() for rel in object_names(n,mode)}
    with tarfile.open(fileobj=stream,mode='r|') as src:
        meta=strict_json(read_member(src,METADATA,MANIFEST_LIMIT))
        require(set(meta)=={'provenance','ledger_sha256','objects'},'unexpected provenance fields')
        require(meta['provenance']==who,'archive belongs to a different run, attempt, source, or compiler')
        ledger=read_member(src,LEDGER,MANIFEST_LIMIT)
        require(sha256(ledger).hexdigest()==meta['ledger_sha256'],'producer receipt hash mismatch')
        runs=validate_ledger(ledger,cut,who)
        by_path={path:runs[n]['generated_bytes'][PurePosixPath(path).name]
                 for n,(_,mode) in cut.items() for path in object_names(n,mode)}
        files=meta['objects']
        require(set(files)==permitted,'missing or additional objects in producer manifest')
        require(all(type(v[0]) is int and v[0]>0 and v[0]==by_path[k] and validate_digest(v[1])
                    for k,v in files.items()),'invalid or inconsistent object metadata')
        require(sum(v[0] for v in files.values())<=LOGICAL_LIMIT,'seed expands beyond the logical allowance')
        for name,(size,expected) in sorted(files.items()):
            member=src.next()
            require(member is not None and member.type==tarfile.REGTYPE and member.name==name and member.size==size,
                    f'unexpected or missing restored object: {name}')
            destination=temporary/name
            destination.parent.mkdir(parents=True,exist_ok=True)
            with destination.open('xb') as out, src.extractfile(member) as payload:
                h=sha256()
                seen=0
                for chunk in iter(lambda:payload.read(1024*1024),b''):
                    out.write(chunk)
                    h.update(chunk)
                    seen+=len(chunk)
            require(seen==size and h.hexdigest()==expected,f'object hash mismatch: {name}')
        require(src.next() is None,'additional members in producer archive')
    return files


def unpack(bundle,digest,cut,who,destination):
    require(not destination.exists(),'consumer object destination already exists')
    require(bundle.is_file() and not bundle.is_symlink() and 0<bundle.stat().st_size<=LIMIT,'invalid seed size or transfer ceiling exceeded')
    require(validate_digest(digest) and digest_file(bundle)==digest,'seed compressed digest mismatch')
    temporary=Path(mkdtemp(prefix='validated-seed-',dir=destination.parent))
    child=subprocess.Popen(['zstd','-q','-d','-c','--',str(bundle)],stdout=subprocess.PIPE)
    try:
        with child.stdout as stream:
            files=restore_tar(stream,cut,who,temporary)
            # Consume only bounded tar padding; an undeclared tail is an error.
            extra=stream.read(10241)
            require(len(extra)<=10240 and not any(extra),'unexpected non-padding after the tar stream')
        require(child.wait()==0,'seed decompression failed')
        temporary.replace(destination)
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
        if temporary.exists():
            shutil.rmtree(temporary)
    return files
