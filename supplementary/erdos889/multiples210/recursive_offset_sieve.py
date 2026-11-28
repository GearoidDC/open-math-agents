"""Explore successive prime residues, checking affine smooth-number families at every hit."""
import argparse
from collections import Counter
from functools import cache
from itertools import permutations
from math import gcd, prod
from time import monotonic

from exponent_rank_pilot import factors, log_table
from low_prime_lattice_bound import add_equation, cap, hermite
from low_prime_lattice_enumeration import exponents
from exceptional_rank_survey import primes_up_to

PRIMES = primes_up_to(3000)


@cache
def step(bases, i):
    """HNF and affine lifting rule; independent of the prescribed residues."""
    d = len(bases)
    prev = step(bases, i-1)[0] if i else [[int(a==b) for b in range(d)] for a in range(d)]
    q = PRIMES[i]
    if q in bases or q == 2:
        return prev, (), 1, ()
    logs = log_table(q)
    c = tuple(logs[b % q] for b in bases)
    g = gcd(q-1, *(sum(a*b for a,b in zip(c, row)) for row in prev))
    target = g % (q-1)
    H, update = add_equation(prev, [0]*d, c, q-1, target)
    return H, c, g, tuple(update)


def lift(bases, origin, i, target):
    q = PRIMES[i]
    target %= q
    if q in bases:
        return origin if not target else None
    if not target:
        return None
    if q == 2:
        return origin
    H, c, g, update = step(bases, i)
    residual = (log_table(q)[target] - sum(a*b for a,b in zip(c, origin))) % (q-1)
    if residual % g:
        return None
    v = [u+(residual//g)*t for u,t in zip(origin, update)]
    for j, row in enumerate(H):
        h = v[j]//row[j]
        if h:
            v = [x-h*y for x,y in zip(v,row)]
    return tuple(v)


@cache
def orientations(bases, i):
    B = step(bases, i)[0]
    out = []
    for perm in permutations(range(len(bases))):
        H = hermite([[row[j] for j in perm] for row in B])
        bs = tuple(bases[j] for j in perm)
        strides = [H[j][j] for j in range(len(bs))]
        widths = [1+(cap(b)-1)//s for b,s in zip(bs, strides)]
        leaves = prod(widths[1:])
        path = 1
        for wid in reversed(widths[1:]):
            path = 1+path*wid
        out.append((perm, bs, H, strides[0], leaves, path))
    return out


def best_shape(shapes, i):
    best = None
    for d, bases, origin in shapes:
        for perm, bs, H, stride, leaves, path in orientations(bases, i):
            first = 1+(origin[perm[0]]-1) % stride
            width = max(0, 1+(cap(bs[0])-first)//stride)
            count = leaves*width
            rank = (count, path*width)
            if best is None or rank < best[0]:
                best = (rank,d,bs,H,tuple(origin[j] for j in perm))
            if count == 0:
                return best
    return best


@cache
def powers(b,q):
    if b % q == 0:
        return [0] * (q-1)
    v = 1
    out = []
    for _ in range(q-1):
        out.append(v)
        v = v*b % q
    return out


def tuple_checked(d, bases, es, p):
    # If n+1 is divisible by small q, the known prime/prime-square
    # dichotomy and n>10^40 leave it impossible.
    seen = set()
    for q in PRIMES:
        if q < p:
            continue
        a = (d - prod(powers(b,q)[e % (q-1)] for b,e in zip(bases,es))) % q
        if a == 1 or (a and a in seen):
            return True
        if a:
            seen.add(a)
    return prod(b**e for b,e in zip(bases,es))-d <= 10**40


def new_shape(d, q, residues):
    bases = tuple(p for p,nr in zip(PRIMES, residues) if p <= d and (nr+d) % p == 0) + (q,)
    origin = (0,)*len(bases)
    for i, nr in enumerate(residues):
        origin = lift(bases, origin, i, nr+d)
        if origin is None:
            return None
    return d,bases,origin


def explore(p, k, qmax, enum_limit, time_limit, stats_out=None):
    start = monotonic()
    j = PRIMES.index(p)
    root_residues = (0,)*j + ((-k) % p,)
    root = new_shape(k, p, root_residues)
    assert root is not None
    counts = Counter()
    missing = []
    def visit(shapes, res, used):
        counts["nodes"] += 1
        if counts["nodes"] % 512 == 0 and monotonic()-start > time_limit:
            raise TimeoutError
        index = len(res) - 1
        (bound, paths), d, bs, H, origin = best_shape(shapes, index)
        if bound == 0:
            counts["empty bound"] += 1
            return
        if bound <= enum_limit and paths <= 10*enum_limit:
            for es in exponents(bs, H, origin):
                counts["tuples"] += 1
                if not tuple_checked(d,bs,es,p):
                    counts["no witness"] += 1
                    if len(missing)<6:
                        missing.append((d,bs,es))
            return
        q = PRIMES[index+1]
        if q > qmax:
            counts["unresolved leaves"] += 1
            counts["unresolved upper"] += bound
            return
        for a in range(q):
            if a == 1 or a in used:
                continue
            nr = (-a) % q
            children = []
            for off,bases,org in shapes:
                v = lift(bases, org, index+1, nr+off)
                if v is None:
                    break
                children.append((off,bases,v))
            else:
                child_res = (*res, nr)
                if a:
                    hit = new_shape(a, q, child_res)
                    if hit is None:
                        continue
                    children.append(hit)
                visit(children, child_res, used | {a} if a else used)
    finished = True
    try:
        visit([root],root_residues,{k})
    except TimeoutError:
        finished = False
    print(f"p={p} k={k} qmax={qmax} enum={enum_limit} complete={finished} "
          f"counts={dict(counts)} examples={missing} seconds={monotonic()-start:.2f}",flush=True)
    if stats_out is not None:
        stats_out.update(counts)
    return finished and not missing and not counts["unresolved leaves"]


if __name__ == "__main__":
    opts = argparse.ArgumentParser()
    opts.add_argument("p",type=int)
    opts.add_argument("offsets", help="Comma-separated offsets or 'all' for surviving low-rank rows")
    opts.add_argument("--qmax",type=int, default=97)
    opts.add_argument("--enum",type=int,default=64)
    opts.add_argument("--seconds",type=float,default=60)
    args = opts.parse_args()
    if args.offsets == "all":
        from low_prime_lattice_bound import EXCLUDED31
        from exponent_rank_pilot import run_prime
        offsets = [k for k in run_prime(args.p,powers=True,return_live=True)
                   if k!=1 and (args.p!=31 or k not in EXCLUDED31)]
    else:
        offsets = [int(k) for k in args.offsets.split(",")]
    ok = True
    for k in offsets:
        ok = explore(args.p,k,args.qmax,args.enum,args.seconds) and ok
    raise SystemExit(0 if ok else 1)
