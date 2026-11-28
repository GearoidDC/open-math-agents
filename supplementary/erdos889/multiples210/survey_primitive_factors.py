"""Estimate the possible savings from cyclotomic primitive divisors of every common power."""
import argparse
import json
from collections import Counter
from functools import cache
from math import gcd,lcm
from pathlib import Path
from time import monotonic

import survey_cyclotomic_characters as base
from recursive_offset_sieve import PRIMES


@cache
def indices(m, pure):
    two = 2
    while m % 2 == 0:
        m //= 2
        two *= 2
    powers = []
    for p in PRIMES[1:]:
        if p > m:
            break
        exps = []
        v = 1
        while m % p == 0:
            v *= p
            m //= p
            exps.append(v)
        if exps:
            powers.append(exps)
    assert m == 1
    if pure:
        values = [1, *(v for group in powers for v in group)]
    else:
        values = [1]
        for group in powers:
            values = [a*b for a in values for b in (1,*group)]
    return tuple(sorted((two*v for v in values if two*v>2), reverse=True))


@cache
def candidate(d, index):
    return tuple((i,p) for i,p in enumerate(PRIMES) if p<=2*d and p%index==1)


def run(pure,bound,reduce,output):
    pairs=Counter()
    records=[]
    def extra(d, rs, org, periods, target):
        m = gcd(*periods, *(v-e for v,e in zip(org,target)))
        full=m
        if m <= max(target):
            return
        choices=[]
        while True:
            seen=[]
            for index in reversed(indices(m,pure)):
                if index>bound: break
                if all(i<len(rs) and (rs[i]+2*d)%p for i,p in candidate(d,index)):
                    seen.append(index)
                    if len(seen)==2:
                        choices.append(tuple(seen))
                        break
            if not reduce or m%2: break
            m//=2
        if choices:
            pair=min(choices,key=lambda p:(max(p),lcm(*p)))
            pairs[pair]+=1
            if output:
                assert not reduce
                records.append(dict(p=row['p'],k=row['k'],d=d,rs=list(rs),M=full,indices=pair))
            return 'primitive'
    initial=json.loads((base.HERE/'cyclotomic-character-survey.json').read_text())
    counts=Counter()
    start=monotonic()
    for row in initial:
        counts.update(base.family(row['p'],row['k'],extra))
    print('pure' if pure else 'all',len(initial),dict(counts),round(monotonic()-start,2),flush=True)
    print('indices',sorted({i for p in pairs for i in p}),'pairs',dict(pairs),flush=True)
    if output:
        output.write_text(json.dumps(records,separators=(',',':')))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--bound',type=int,default=10**100)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    run(not args.all,args.bound,args.reduce,args.output)
