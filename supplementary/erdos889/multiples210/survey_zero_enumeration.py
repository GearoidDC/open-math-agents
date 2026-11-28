"""Run the recursive prime-offset sieve with exponent-tuple enumeration disabled.

A lattice only needs the projection onto each individual exponent. The
period of that projection is the gcd of the corresponding basis column.
"""
import argparse
import json
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path
from time import monotonic

from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES, lift, new_shape, step


@cache
def projection(bases,index):
    H = step(bases,index)[0]
    return tuple(gcd(*(row[j] for row in H)) for j in range(len(bases)))


def family(p,k,limit,timeout):
    j=PRIMES.index(p)
    res0=(0,)*j+((-k)%p,)
    counts=Counter()
    maxq=p
    if k==1:
        return {"states":1,"successor":1,"max_prime":p}
    first=new_shape(k,p,res0)
    assert first is not None
    stop=monotonic()+timeout
    def visit(shapes,res,used):
        nonlocal maxq
        counts["states"]+=1
        if monotonic()>stop:
            raise TimeoutError
        idx=len(res)-1
        for _,bs,v in shapes:
            if any(1+(u-1)%m>cap(b) for u,m,b in zip(v,projection(bs,idx),bs)):
                counts["exponent"]+=1
                return
        q=PRIMES[len(res)]
        if q>limit:
            counts["depth_left"]+=1
            return
        maxq=max(q,maxq)
        for hit in range(q):
            if hit==1 or hit in used:
                continue
            nr=(-hit)%q
            child=[]
            for d,bs,u in shapes:
                v=lift(bs,u,idx+1,nr+d)
                if v is None:
                    break
                child.append((d,bs,v))
            else:
                rr=(*res,nr)
                if hit:
                    h=new_shape(hit,q,rr)
                    if h is None:
                        continue
                    child.append(h)
                visit(child,rr,used|{hit} if hit else used)
                continue
            counts["existing_shape_rejected"]+=1
    try:
        visit([first],res0,{k})
    except TimeoutError:
        counts["timeout"]=1
    return dict(counts,max_prime=maxq)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--min",type=int,default=31)
    parser.add_argument("--max",type=int,default=443)
    parser.add_argument("--qmax",type=int,default=997)
    parser.add_argument("--seconds",type=int,default=60)
    parser.add_argument("--out",required=True)
    args=parser.parse_args()
    folder=Path(__file__).resolve().parent
    source=json.loads((folder/"exponent-offset-survey.json").read_text())
    families=source["ranges"][0]["surviving_offsets_by_prime"]
    rows=[]
    start=monotonic()
    for p,ks in families.items():
        p=int(p)
        if not args.min<=p<=args.max:
            continue
        for k in ks:
            rows.append({"p":p,"k":k,**family(p,k,args.qmax,args.seconds)})
        out=folder/args.out
        out.write_bytes((json.dumps(rows,separators=(",",":"))+"\n").encode("utf-8"))
        print(f"through p={p}, {len(rows)} families, {sum(r['states'] for r in rows)} states, "
              f"max q={max(r['max_prime'] for r in rows)}, "
              f"unresolved={sum(bool(r.get('timeout') or r.get('depth_left')) for r in rows)}, "
              f"{monotonic()-start:.1f}s",flush=True)
    raise SystemExit(int(any(r.get("timeout") or r.get("depth_left") for r in rows)))
