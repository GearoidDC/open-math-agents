"""Replay the low-prime trees with early exclusions of forced twelfth powers."""
import argparse
from collections import Counter
from functools import cache
import json
from math import gcd
from pathlib import Path
from time import monotonic
from recursive_offset_sieve import PRIMES, lift, new_shape
from low_prime_lattice_bound import cap
from survey_zero_enumeration import projection

@cache
def target(d,bases):
    exps=[]
    for b in bases:
        e=0
        while d%b==0:
            d//=b
            e+=1
        exps.append(e)
    return tuple(exps) if d==1 else ()

@cache
def old_indices(d):
    return tuple(i for i,q in enumerate(PRIMES) if q<=2*d and q%8==1)

def family(p,k):
    counts=Counter()
    index=PRIMES.index(p)
    residues=(0,)*index+((-k)%p,)
    base=new_shape(k,p,residues)
    assert base is not None
    def visit(shapes,res,used):
        counts["states"]+=1
        idx=len(res)-1
        for d,bases,v in shapes:
            periods=projection(bases,idx)
            if any(1+(t-1)%m>cap(b) for t,m,b in zip(v,periods,bases)):
                counts["over_cap"]+=1
                return
            expected=target(d,bases)
            if expected and all(m%12==0 and (t-e)%12==0 for t,e,m in zip(v,expected,periods)):
                if (p in (31,37) and d<=30) or all(i<len(res) and (res[i]+2*d)%PRIMES[i] for i in old_indices(d)):
                    counts["twelfth"]+=1
                    return
        q=PRIMES[len(res)]
        if q>499:
            counts["unresolved"]+=1
            return
        counts["splits"]+=1
        counts["edges"]+=q
        for h in range(q):
            if h==1 or h in used:continue
            a=(-h)%q
            child=[]
            for d,bases,v in shapes:
                u=lift(bases,v,idx+1,a+d)
                if u is None: break
                child.append((d,bases,u))
            else:
                rr=(*res,a)
                if h:
                    additional=new_shape(h,q,rr)
                    if additional is None:continue
                    child.append(additional)
                visit(child,rr,used|{h} if h else used)
    if k==1:return dict(successor=1)
    visit([base],residues,{k})
    return dict(counts)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--min",type=int,default=31)
    parser.add_argument("--max",type=int,default=443)
    args=parser.parse_args()
    wd=Path(__file__).resolve().parent
    pks=json.loads((wd/"exponent-offset-survey.json").read_text())["ranges"][0]["surviving_offsets_by_prime"]
    result=[]
    totals=Counter()
    start=monotonic()
    for s,ks in pks.items():
        p=int(s)
        if not args.min<=p<=args.max:continue
        for k in ks:
            counts=family(p,k)
            totals.update(counts)
            result.append(dict(p=p,k=k,**counts))
        print(p,len(result),dict(totals),round(monotonic()-start,1),flush=True)
    (wd/f"twelfth-survey-{args.min}-{args.max}.json").write_text(json.dumps(result,separators=(",",":")))
    if totals["unresolved"]:raise SystemExit(1)