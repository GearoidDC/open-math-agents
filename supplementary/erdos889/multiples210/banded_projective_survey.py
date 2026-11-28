"""Exact two-band projective comparison for the high first-missing primes.

Run with Python and NumPy. All row arithmetic uses signed integers, with an
explicit bound before the large matrix product. The program relies on the
Lean input bounds and reports its finite comparisons separately.
"""
from bisect import bisect_right
from collections import Counter
from math import isqrt, prod
from time import monotonic

import numpy as np

from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors


def logarithms(q, ell):
    generator = next(g for g in range(2, q) if all(
        pow(g,(q-1)//r,q) != 1 for r in factors(q-1)))
    residues = np.zeros(q, dtype=np.int32)
    x = 1
    for j in range(q-1):
        residues[x] = j % ell
        x = x*generator % q
    assert x == 1
    return residues


def normalized(columns, ell):
    first = columns[np.arange(len(columns)), np.argmax(columns != 0, axis=1)]
    inverses = np.array([0, *(pow(x,-1,ell) for x in range(1,ell))], dtype=np.int32)
    return (columns * inverses[first,None] % ell).astype(np.uint8)


def compare(primes, upper, lower, ell, rows):
    cutoff = isqrt(upper)
    small = np.array([p for p in primes if p<=cutoff])
    bases = np.array([p for p in primes if cutoff<p<=upper])
    tables = [logarithms(q,ell) for q in rows]
    original = np.array([tbl[small % q] for tbl,q in zip(tables,rows)])
    left = original.copy()
    weights = np.eye(len(rows),dtype=np.int32)
    for j in range(len(small)):
        i = j+int(np.flatnonzero(left[j:,j])[0])
        left[[j,i]] = left[[i,j]]
        weights[[j,i]] = weights[[i,j]]
        inv = pow(int(left[j,j]),-1,ell)
        left[j] = left[j]*inv % ell
        weights[j] = weights[j]*inv % ell
        c = left[j+1:,j,None].copy()
        left[j+1:] = (left[j+1:] - c*left[j]) % ell
        weights[j+1:] = (weights[j+1:] - c*weights[j]) % ell
    weights = weights[len(small):]
    assert len(rows)*(ell-1)**2 < 2**31
    assert not np.any(weights @ original % ell)
    assert max(rows) <= lower
    projected = (weights @ np.array([tbl[bases%q] for tbl,q in zip(tables,rows)]) % ell).T
    canonical = normalized(projected,ell)
    # For each key, the largest prime suffices to check all smaller r.
    seen = {}
    for p,col in zip(bases,canonical):
        if p>lower:
            assert np.any(col), ("zero column",int(p),ell)
            seen[col.tobytes()] = int(p)
    row_index = {q:i for i,q in enumerate(rows)}
    for r,col,sig in zip(bases,projected,canonical):
        assert seen.get(sig.tobytes(),0)<=r, ("proportional",int(r),ell)
        if int(r) in row_index:
            err = weights[:,row_index[int(r)]]
            plane = np.vstack((err,(col+np.arange(ell)[:,None]*err) % ell))
            for point in normalized(plane,ell):
                assert seen.get(point.tobytes(),0)<=r, ("erasure",int(r),ell)
    return len(small),len(weights)


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    primes = primes_up_to(690000)
    orders = (5,7,11,13,17)
    start = monotonic()
    totals = Counter()
    for upper,lower in [(690000,23087),(23087,6500)]:
        small_count = bisect_right(primes,isqrt(upper))
        active = [p for p in primes if lower<p<=upper]
        # The exact integer inequality sets the number of output coordinates.
        for ell in orders:
            extra = next(d for d in range(1,100) if ell**d >= 2**44)
            rows = [q for q in primes if q>isqrt(upper) and q%ell==1][:small_count+extra]
            nuisance,dimensions = compare(primes, upper, lower, ell, rows)
            print(f"{lower}<p<={upper}, order={ell}, fixed={nuisance}, "
                  f"rows={len(rows)}, dimensions={dimensions}, max_q={max(rows)}",flush=True)
            totals["panels"] += 1
            totals["high_columns"] += len(active)
        assert prod(orders) > 650917//(active[0].bit_length()-1)
        totals["primes"] += len(active)
        totals["offset_families"] += sum(p-1 for p in active)
    print(dict(totals), f"seconds={monotonic()-start:.2f}")


if __name__ == "__main__":
    main()
