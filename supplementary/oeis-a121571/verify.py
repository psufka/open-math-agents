"""Rebuild the checkers and verify the finite certificates and exact exception count."""
import argparse
import csv
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

from verify_intervals import BOUNDARY, HERE, read_intervals, verify_tail, prime


def run(args, **kwargs):
    return subprocess.run([str(a) for a in args],check=True,**kwargs)


def compile_program(source, target, flags):
    compiler = shlex.split(os.environ.get('CXX','c++'))
    run([*compiler,'-std=c++20','-O3',HERE/source,'-o',target,*flags])


def gmp_flags():
    custom=os.environ.get('GMP_PREFIX')
    if custom:
        prefix=Path(custom)
        return [f'-I{prefix}/include',f'-L{prefix}/lib','-lgmpxx','-lgmp']
    for prefix in (Path('/opt/homebrew/opt/gmp'),Path('/usr/local/opt/gmp')):
        if (prefix/'include/gmpxx.h').exists():
            return [f'-I{prefix}/include',f'-L{prefix}/lib','-lgmpxx','-lgmp']
    return ['-lgmpxx','-lgmp']


def verify_count(work):
    executable=work/'counter'
    compile_program('count_exceptions.cpp',executable,['-lz'])
    out=run([executable,'all',BOUNDARY,work/'count'],stdout=subprocess.PIPE,text=True).stdout
    if out != (HERE/'count_result.txt').read_text():
        raise ValueError(f'Unexpected total: {out}')
    actual=(work/'count/residues.tsv').read_bytes()
    if actual != (HERE/'residues.tsv').read_bytes():
        raise ValueError('Recalculated residue counts differ from the supplied table')
    rows=list(csv.DictReader(actual.decode().splitlines(),delimiter='\t'))
    assert [int(r['residue']) for r in rows] == list(range(240))
    assert max(int(r['last_missing']) for r in rows)==BOUNDARY
    assert sum(int(r['missing']) for r in rows)==31_332_338_304
    assert sum(int(r['missing'])+int(r['represented']) for r in rows)==BOUNDARY+1
    print(out.strip(),flush=True)
    print('All 240 recalculated residue totals matched.',flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Use standard Python with assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part',choices=['all','coverage','count'],default='all')
    parser.add_argument('--packed',action='store_true',help='also run the independent packed-word boundary audit')
    parser.add_argument('--independent-count',action='store_true',help='also run the independent Python count')
    mode=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='a121571-proof-') as temp:
        work=Path(temp)
        if mode.part != 'count':
            verify_tail(*read_intervals(work))
            program=work/'audit'
            compile_program('verify_windows.cpp',program,gmp_flags())
            output=run([program,work/'leaves.txt',work/'windows.txt','all'],stdout=subprocess.PIPE,text=True).stdout
            print(output,end='',flush=True)
            exceptions={int(line.split()[1]) for line in output.splitlines() if line.startswith('k6_exception ')}
            witnesses=json.loads((HERE/'six_prime_witnesses.json').read_text())
            assert len(exceptions)==29 and exceptions=={int(q) for q in witnesses}
            for q,primes in witnesses.items():
                assert len(primes)==len(set(primes))==6 and all(p>=7 and prime(p) for p in primes)
                assert sum((p**4-1)//240 for p in primes)==int(q)
            print('All 29 explicit six-prime witnesses checked.',flush=True)
            if mode.packed:
                program=work/'packed'
                compile_program('verify_windows_packed.cpp', program,[])
                run([program,5,6,7,8])
        if mode.part != 'coverage':
            verify_count(work)
            if mode.independent_count:
                independent=work/'independent'
                run([sys.executable,HERE/'count_independently.py',BOUNDARY,independent])
                if (independent/'residues.tsv').read_bytes() != (HERE/'residues.tsv').read_bytes():
                    raise ValueError('Independent count differs from the checked residue table')
                print('The independent Python count reproduced every residue.',flush=True)
    print('All requested checks passed.',flush=True)

if __name__=='__main__':
    main()
