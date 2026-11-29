"""Second implementation: prime-major DP, with compressed Python-integer blocks."""
import csv
import ctypes
import ctypes.util
import math
import pickle
import sys
import time
import zlib
from itertools import combinations
from pathlib import Path

B = int(sys.argv[1]); folder = Path(sys.argv[2]); folder.mkdir(parents=True, exist_ok=True)
page_bits = int(sys.argv[3]) if len(sys.argv) > 3 else 262144
assert page_bits > 0 and page_bits % 8 == 0
page_bytes = page_bits // 8
mask = (1 << page_bits) - 1
pages = B // 240 // page_bits + 1
full = None                             # 0, None, or an immutable compressed byte string
zero = 0
prime_limit = math.isqrt(math.isqrt(B))
sieve = bytearray([1]) * (prime_limit + 1)
if len(sieve) > 0: sieve[0] = 0
if len(sieve) > 1: sieve[1] = 0
for divisor in range(2, math.isqrt(prime_limit)+1):
    if sieve[divisor]:
        sieve[divisor*divisor::divisor] = bytes((prime_limit-divisor*divisor)//divisor+1)
weights = [p**4//240 for p in range(7,prime_limit+1) if sieve[p]]
assert all(p**4 % 240 == 1 for p in range(7,prime_limit+1) if sieve[p])
prefix=0; max_card=0
for x in weights:
    prefix+=x
    if 240*prefix+max_card+1 > B: break
    max_card+=1

# LZ4 and zlib are interchangeable storage codecs. Arithmetic only inspects the
# reconstructed integer. Use zlib on platforms without the optional LZ4 library.
codec = sys.argv[4] if len(sys.argv) > 4 else 'zlib'
if codec == 'lz4':
    lib = ctypes.CDLL(ctypes.util.find_library('lz4') or '/opt/homebrew/lib/liblz4.dylib')
    dest_capacity = lib.LZ4_compressBound(page_bytes)
    compressed_buffer = ctypes.create_string_buffer(dest_capacity)
    clear_buffer = ctypes.create_string_buffer(page_bytes)
    def compress(raw):
        n = lib.LZ4_compress_fast(raw,compressed_buffer,len(raw),dest_capacity,1)
        if n <= 0: raise RuntimeError('LZ4 compression failed')
        return ctypes.string_at(compressed_buffer,n)
    def decompress(raw):
        n = lib.LZ4_decompress_safe(raw,clear_buffer,len(raw),page_bytes)
        if n != page_bytes: raise RuntimeError('LZ4 decompression failed')
        return memoryview(clear_buffer).cast('B')
else:
    assert codec == 'zlib'
    def compress(raw): return zlib.compress(raw,1)
    def decompress(raw): return zlib.decompress(raw)

def decode(v):
    if v is full: return mask
    if v == 0: return 0
    return int.from_bytes(decompress(v), 'little')

def pack(v):
    if v == 0: return zero
    if v == mask: return full
    return compress(v.to_bytes(page_bytes, 'little'))

def rowpath(k): return folder / ('cache-%d.pkl'%k)

class Table:
    def __init__(self):
        self.rows=[[0]*pages for _ in range(max_card+1)]
        self.rows[0][0]=pack(1)
        self.sizes=[0]*(max_card+1); self.sizes[0]=len(self.rows[0][0]); self.resident=self.sizes[0]
        self.budget=200_000_000
    def read(self,k):
        if self.rows[k] is None:
            with rowpath(k).open('rb') as f: return pickle.load(f)
        return self.rows[k]
    def assign(self,k,row):
        if self.rows[k] is not None: self.resident-=self.sizes[k]
        self.sizes[k]=sum(len(x) for x in row if isinstance(x,bytes))
        self.resident+=self.sizes[k];self.rows[k]=row
        while self.resident>self.budget:
            large=max((i for i,r in enumerate(self.rows) if r is not None), key=self.sizes.__getitem__)
            with rowpath(large).open('wb') as f: pickle.dump(self.rows[large],f,protocol=4)
            self.rows[large]=None;self.resident-=self.sizes[large]

def combine(old, source, w):
    d, rem=divmod(w,page_bits)
    out=old.copy()
    for b in range(d,pages):
        if old[b] is full: continue
        a=source[b-d]; prev=source[b-d-1] if rem and b>d else 0
        if a==0 and prev==0:continue
        if a is full and (rem==0 or prev is full):out[b]=full;continue
        val=(decode(a)<<rem) & mask
        if rem:val|=decode(prev)>>(page_bits-rem)
        oldval=decode(old[b]); merged=oldval|val
        if merged!=oldval:out[b]=pack(merged)
    return out

def pop(v):
    if hasattr(int,'bit_count'):return v.bit_count()
    return sum(v.to_bytes((v.bit_length()+7)//8,'little').translate(pop_table))
pop_table=bytes(bin(i).count('1') for i in range(256))
start=time.monotonic();table=Table()
for i,w in enumerate(weights,1):
    # Ascending order is intentional. `previous` retains the old row from before
    # this prime, so each update uses only representations that exclude this prime.
    previous=table.read(0)
    for k in range(1,min(i,max_card)+1):
        old=table.read(k)
        new=combine(old,previous,w)
        table.assign(k,new)
        previous=old
    if i%10==0 or i==len(weights):
        print('processed',i,'of',len(weights),'compressed bytes',sum(table.sizes),'seconds',round(time.monotonic()-start,1),flush=True)

# Compute the eight special-prime shifts independently from their powers.
shifts=[sum(a) for k in range(4) for a in combinations([2**4,3**4,5**4],k)]
rows=[]
for r in range(min(B+1,240)):
    choices=[(k,(s+k)//240) for k in range(max_card+1) for s in shifts if (s+k)%240==r]
    choices=[(table.read(k),d) for k,d in choices]
    top=(B-r)//240; total=0; greatest=0
    for b in range(top//page_bits+1):
        upto=min(page_bits,top+1-page_bits*b)
        v=0
        for row,d in choices:
            a=row[b];prev=row[b-1] if d and b else 0
            if a is full and (d==0 or prev is full):v=mask;break
            v|=(decode(a)<<d)&mask
            if d:v|=decode(prev)>>(page_bits-d)
        use=(1<<upto)-1 if upto<page_bits else mask
        absent=(~v)&use
        if absent:
            total+=upto if absent==use else pop(absent)
            greatest=240*(page_bits*b+absent.bit_length()-1)+r
    rows.append((r,total,top+1-total,greatest))
with (folder/'residues.tsv').open('w') as f:
    writer=csv.writer(f,delimiter='\t',lineterminator='\n')
    writer.writerow(('residue','missing','represented','last_missing'));writer.writerows(rows)
for f in folder.glob('cache-*.pkl'):f.unlink()
print('bound',B,'nonrepresentable',sum(x[1] for x in rows),'greatest',max(x[3] for x in rows),'seconds',round(time.monotonic()-start,1),flush=True)
