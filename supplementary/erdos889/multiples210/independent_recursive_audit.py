"""Independent replay of consecutive-prime residue splitting.

Rebuild each complete affine system without the incremental lifting cache.
Use direct modular exponentiation and a separate triangular box enumerator.
"""
from collections import Counter
from functools import cache
from itertools import permutations
from math import prod
from sys import argv
from time import perf_counter

from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import run_prime
from low_prime_lattice_bound import affine_lattice, cap, hermite, BITS, log_weight

PRIMES=primes_up_to(3000)
TERMINAL_LIMIT=192


@cache
def orientations(bs,B):
    out=[]
    for ix in permutations(range(len(bs))):
        H=hermite([[r[j] for j in ix] for r in B])
        base=tuple(bs[j] for j in ix)
        widths=[1+(cap(b)-1)//H[i][i] for i,b in enumerate(base)]
        prod_paths=path=1
        for w in reversed(widths[1:]):
            prod_paths*=w
            path=1+w*path
        out.append((ix,base,H,prod_paths,path))
    return out


def enumerate_box(bs,H,origin):
    opts=[origin]
    for j,b in enumerate(bs):
        out=[]
        diag=H[j][j]
        for current in opts:
            entry=1+(current[j]-1)%diag
            for exponent in range(entry,cap(b)+1,diag):
                delta=(exponent-current[j])//diag
                following=[v+delta*step for v,step in zip(current,H[j])]
                out.append(following)
        opts=out
    for v in opts:
        if sum(log_weight(b)*e for b,e in zip(bs,v))<1024*BITS:
            yield v


def tuple_discharge(k,bs,es):
    seen={}
    for q in PRIMES:
        nr=(prod(pow(b,e,q) for b,e in zip(bs,es))-k)%q
        if nr:
            hit=q-nr
            if hit==1: return True
            if hit in seen: return True
            seen[hit]=q
    return prod(b**e for b,e in zip(bs,es))-k<=10**40


def audit(p,k,counters):
    j=PRIMES.index(p)
    initial=tuple([0]*j+[(-k)%p])
    def visit(residues):
        counters['nodes']+=1
        known=list(zip(PRIMES,residues))
        # Recover the entire collision and shape list from the node itself.
        hits=[((-n)%q,q) for q,n in known if n]
        if any(h==1 for h,q in hits) or len(hits)!=len({h for h,_ in hits}):
            return True
        best=None
        for h,q in hits:
            bs=tuple(r for r,nr in known if (nr+h)%r==0 and (r<=h or r==q))
            # A second already-known fresh factor excludes the branch immediately.
            if any(r>h and r!=q and (nr+h)%r==0 for r,nr in known):
                return True
            assert q in bs and len(bs)==len(set(bs))
            lattice=affine_lattice(bs,[(r,nr+h) for r,nr in known])
            if lattice is None: return True
            B,origin=lattice
            for ix,base,H,leaves,path in orientations(bs,tuple(map(tuple,B))):
                j0=ix[0]
                low=1+(origin[j0]-1)%H[0][0]
                width=max(0,1+(cap(bs[j0])-low)//H[0][0])
                if not width: return True
                cost=max(leaves*width,(path*width)//8)
                if best is None or cost<best[0]:
                    best=(cost,h,base,H,[origin[z] for z in ix])
        cost,h,base,H,orig=best
        if cost<=TERMINAL_LIMIT:
            counters['boxes']+=1
            for es in enumerate_box(base,H,orig):
                # A direct independent check of every enumerated candidate.
                assert all(prod(pow(b,e,q) for b,e in zip(base,es))%q==(nr+h)%q for q,nr in known)
                counters['tuples']+=1
                if not tuple_discharge(h,base,es):
                    return False
            return True
        q=PRIMES[len(residues)]
        if q>499: return False
        # Descend over residues of n itself, in descending order.
        occupied={h for h,_ in hits}|{1}
        for nr in reversed(range(q)):
            if nr and (-nr)%q in occupied: continue
            if not visit((*residues,nr)): return False
        return True
    return visit(initial)


def main():
    start=perf_counter()
    if len(argv)>2 and argv[1]!='--range':
        chosen=[(int(argv[1]),int(argv[2]))]
    else:
        lo,hi=map(int,argv[2:4] or [31,443])
        chosen=[(p,k) for p in PRIMES if lo<=p<=hi for k in run_prime(p,powers=True,return_live=True) if k>1]
    totals=Counter()
    unresolved=[]
    last=None
    for p,k in chosen:
        if p!=last and last is not None: print(f"through {last}: {dict(totals)}",flush=True)
        last=p
        if not audit(p,k,totals): unresolved.append((p,k))
        totals['families']+=1
    print(f"{dict(totals)}, unresolved={unresolved}, seconds={perf_counter()-start:.3f}",flush=True)
    assert not unresolved


if __name__=='__main__':
    main()
