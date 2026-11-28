"""Enumerate small-count exponent lattices and seek fresh-prime witnesses.

A tuple is counted only when it passes the upper bit budget used in the
lattice survey. All pruning is integral. A surviving tuple may still fail the
exact size cut or other necessary conditions. No Lean compilation is implied.
"""
from collections import Counter
from math import prod
from sys import argv
from time import perf_counter

from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors, run_prime
from low_prime_lattice_bound import BITS, build_lattice, log_weight, hermite, val, cap, EXCLUDED31
from itertools import permutations


def choose(k,bases,B):
    pick=None
    for perm in permutations(range(len(bases))):
        bs=tuple(bases[i] for i in perm)
        orig=[val(k,b) for b in bs]
        H=hermite([[row[i] for i in perm] for row in B])
        count=paths=1
        for j,b in enumerate(bs):
            start=1+(orig[j]-1)%H[j][j] if j==0 else 1
            count*=max(0,1+(cap(b)-start)//H[j][j])
            paths+=count
        if pick is None or paths<pick[0]:
            pick=(paths,bs,H,orig)
    return pick[1:]


def exponents(bs,H,orig, bits=BITS):
    weights=[log_weight(b) for b in bs]
    def walk(i, budget, v, chosen):
        if i==len(bs):
            yield chosen
            return
        step=H[i][i]
        low=1+(v[i]-1)%step
        for e in range(low,budget//weights[i]+1, step):
            factor=(e-v[i])//step
            new=[v[j]+factor*H[i][j] for j in range(len(bs))]
            yield from walk(i+1,budget-e*weights[i],new,(*chosen,e))
    yield from walk(0,1024*bits-1,orig,())


def witness(k,bs,es,available):
    seen=set()
    for q in available:
        nmod=(prod(pow(b,e,q) for b,e in zip(bs,es))-k)%q
        if nmod:
            offset=q-nmod
            if offset in seen:
                return q
            seen.add(offset)
    return None


def main():
    lo, hi=map(int,argv[1:3] or [101,443])
    upper=int(argv[3]) if len(argv)>3 else 3000
    primes=primes_up_to(max(upper,hi))
    checked=left=0
    peak=0
    largest=[]
    begin=perf_counter()
    for p in [v for v in primes if lo<=v<=hi]:
        eligible=[q for q in primes if p<=q<=upper]
        done=bad=0
        for k in run_prime(p,powers=True,return_live=True):
            if k==1 or (p==31 and k in EXCLUDED31):
                continue
            bases=(*factors(k),p)
            B=build_lattice(bases,[q for q in primes if q<p])
            bs,H,origin=choose(k,bases,B)
            for es in exponents(bs,H,origin):
                done+=1
                cert=witness(k,bs,es,eligible)
                if cert is None:
                    bad+=1
                    largest.append((p,k,bs,es))
                else:
                    peak=max(peak,cert)
        checked+=done
        left+=bad
        print(f"p={p}, tested={done}, no witness={bad}",flush=True)
    print(f"total={checked}, no witness={left}, largest witness prime={peak}, "
          f"seconds={perf_counter()-begin:.3f}")
    print("first unresolved tuples:",largest[:10])


if __name__=="__main__":
    main()
