"""Intersect the two different factorizations forced by two missing primes.

The first missing prime p hits n+k. Split its survivors by the next missing
prime q and its first offset j. Count both representations under the same
residue constraints and use the smaller bound. Exact-integer experiment.
"""
import sys
from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors
from low_prime_lattice_bound import affine_lattice, bounds


def branch_bound(bases, offset, residues):
    constraints = [(a, (r+offset) % a) for a,r in residues]
    lattice = affine_lattice(bases, constraints)
    if lattice is None:
        return 0
    H, origin = lattice
    return bounds(offset, bases, H, origin=origin)[0]


def split(p, k, ceiling=449):
    primes = primes_up_to(ceiling)
    base = (*factors(k), p)
    residues = [(a, 0 if a != p else (-k) % p) for a in primes if a <= p]
    before = branch_bound(base, k, residues)
    original = before
    history = []
    for q in primes:
        if q <= p or not before:
            continue
        jcounts = []
        for j in range(1,q):
            if j == k:
                continue  # both p and q are fresh here
            joint = [*residues, (q, (-j) % q)]
            left = branch_bound(base, k, joint)
            if not left:
                continue
            # Of primes below q, only p does not divide n. Its offset k is fixed.
            other = set(factors(j)) - {p}
            if (j-k) % p == 0:
                other.add(p)
            right = branch_bound((*sorted(other),q),j,joint)
            if right:
                jcounts.append((min(left,right),j))
        history.append((q,before,jcounts))
        residues.append((q,0))
        before = branch_bound(base,k,residues)
    count = before  # Includes the possible case in which all observed q divide n.
    for q,prev,rows in reversed(history):
        count = min(prev, count+sum(c for c,_ in rows))
    biggest = sorted(((c,q,j) for q,_,rows in history for c,j in rows),reverse=True)[:5]
    print(f'p={p} k={k} initial={original} split_upper={count} last_q={history[-1][0] if history else p} '
          f'unsplit_tail={before} nonempty_children={sum(len(t[2]) for t in history)} '
          f'largest_children={biggest}',flush=True)
    return original,count


if __name__ == '__main__':
    for p in (map(int,sys.argv[1:]) if sys.argv[1:] else [31,37,41]):
        split(p,30)
