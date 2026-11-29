"""Validate the constructive interval proof and export the finite subset-sum obligations."""
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOUNDARY = 340_250_525_752


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def combined(intervals):
    (left, end), *other = sorted(intervals)
    assert left <= end
    for a, b in other:
        assert a <= b and a <= end + 1
        end = max(end, b)
    return left, end


def read_intervals(directory):
    d = json.loads((HERE / 'intervals.json').read_text())
    primes = d['primes']
    assert primes == [p for p in range(7, 824) if prime(p)]
    weights = [(p**4 - 1) // 240 for p in primes]
    assert all(240*w + 1 == p**4 for p, w in zip(primes, weights))
    prefix = [0]
    for w in weights:
        prefix.append(prefix[-1] + w)
    claims, leaves = [], []
    for tag, *args in d['nodes']:
        if tag == 'E':
            n, k, a, b = args
            assert 0 <= k <= n <= len(primes) and 0 <= a <= b <= prefix[n]
            leaves.append((n, k, a, b))
        elif tag == 'T':
            i, n = args
            assert 0 <= i < len(claims)
            old, k, a, b = claims[i]
            assert old < n <= len(primes)
            k, a, b = k + 1, a + weights[n-1], b + weights[n-1]
        elif tag == 'F':
            i, n = args
            assert 0 <= i < len(claims)
            old, k, a, b = claims[i]
            assert old <= n <= len(primes)
            k, a, b = n - k, prefix[n] - b, prefix[n] - a
        else:
            assert tag == 'U' and args and all(0 <= i < len(claims) for i in args)
            children = [claims[i] for i in args]
            n, k = max(s[0] for s in children), children[0][1]
            assert all(s[1] == k for s in children)
            a, b = combined([s[2:] for s in children])
        claims.append((n, k, a, b))

    lower, upper = d['core_lower'], d['core_upper']
    assert BOUNDARY < lower <= upper
    choices = {sum(p**4 for i, p in enumerate((2, 3, 5)) if mask >> i & 1) for mask in range(8)}
    windows = {k: [] for k in range(5, 9)}
    assert len(d['roots']) == 240
    for residue, (r, start, cover) in enumerate(d['roots']):
        assert r == residue and BOUNDARY < start <= lower
        first, last = (start-r+239)//240, (upper-r)//240
        parts = []
        for i, small in cover:
            assert 0 <= i < len(claims) and small in choices
            n, k, a, b = claims[i]
            assert n <= len(primes) and (k + small) % 240 == r
            shift = (k+small)//240
            parts.append((a + shift, b + shift))
        a, b = combined(parts)
        assert a <= first <= last <= b
        if start > BOUNDARY + 1:
            matches = [(k, s) for k in windows for s in (81, 706) if (k+s) % 240 == r]
            assert len(matches) == 1
            k, s = matches[0]
            assert s in choices and s-65 in choices and (start-k-s)%240 == 0
            windows[k].append(((BOUNDARY-k-s)//240+1, (start-k-s)//240-1))
    unique = sorted(set(leaves))
    assert len(unique) == 118
    (directory/'leaves.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in unique))
    bounds = [(k,min(x[0] for x in v),max(x[1] for x in v)) for k,v in windows.items()]
    assert all(a <= b for _,a,b in bounds)
    (directory/'windows.txt').write_text(''.join(f'{k} {a} {b}\n' for k,a,b in bounds))
    print(f'{len(claims):,} checked interval nodes, 240 covered residues and {len(bounds)} remaining quotient windows.',flush=True)
    return primes[-1], lower, upper


def verify_tail(previous, lower, upper):
    width = upper - lower + 1
    rows = json.loads((HERE/'tail.json').read_text())
    for candidate, generator, exponent, odd in rows:
        assert previous < candidate and candidate**4 <= width
        assert odd > 0 and odd % 2 == 1 and exponent >= 1 and candidate-1 == 2**exponent*odd
        factors = {2}
        remaining = odd
        for d in range(3,isqrt(odd)+1,2):
            if remaining % d == 0:
                assert prime(d)
                factors.add(d)
                while remaining % d == 0:
                    remaining //= d
        if remaining > 1:
            assert prime(remaining)
            factors.add(remaining)
        assert pow(generator,candidate-1,candidate) == 1
        assert all(pow(generator,(candidate-1)//q,candidate) != 1 for q in factors)
        width += candidate**4
        previous = candidate
    assert width >= (2**65)**4
    print(f'{len(rows)} checked Lucas certificates and interval extensions reach the analytic threshold.',flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    directory = parser.parse_args().directory
    directory.mkdir(parents=True,exist_ok=True)
    verify_tail(*read_intervals(directory))
