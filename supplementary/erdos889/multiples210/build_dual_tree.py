"""Export a complete first-offset certificate tree with interned rejection leaves."""
import argparse
import json
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path
from time import monotonic

from dual_certificates import dual_certificate, verify
from exponent_rank_pilot import log_table
from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES, step, lift, new_shape


@cache
def periods(bases,i):
    H=step(bases,i)[0]
    return tuple(gcd(*(r[j] for r in H)) for j in range(len(bases)))


def build(p,k,limit):
    nodes=[]
    leaves=[]
    ids={}
    counts=Counter()
    def leaf(d,bs,rr):
        cert=dual_certificate(bs,rr,d)
        assert cert and verify(cert,bs,rr,d)
        counts[cert.kind]+=1
        rs=dict(zip(PRIMES,rr))
        terms=[]
        for q,w in cert.weights:
            t=(rs[q]+d)%q
            terms.append((q,w,t,log_table(q)[t]))
        bad=(rs[cert.bad_q]+d)%cert.bad_q if cert.bad_q is not None else None
        key=(d,bs,cert,tuple(terms),bad)
        if key not in ids:
            ids[key]=len(leaves)
            leaves.append(dict(d=d,bases=bs,kind=cert.kind,N=cert.modulus,H=cert.scale,base=cert.base,
                               rhs=cert.rhs,terms=terms,bad_q=cert.bad_q,bad_target=bad))
        return -1-ids[key]
    def visit(shapes,rs):
        i=len(rs)-1
        for d,bs,u in shapes:
            if any(1+(v-1)%m>cap(b) for b,v,m in zip(bs,u,periods(bs,i))):
                return leaf(d,bs,rs)
        q=PRIMES[i+1]
        assert q<=limit
        children=[]
        pos=len(nodes)+1
        nodes.append(dict(q=q,children=children))
        for h in range(q):
            if h==1 or any(h==d for d,_,_ in shapes):
                children.append(0)
                continue
            nr=(-h)%q
            rr=(*rs,nr)
            updates=[]
            for d,bs,u in shapes:
                v=lift(bs,u,i+1,nr+d)
                if v is None:
                    children.append(leaf(d,bs,rr))
                    break
                updates.append((d,bs,v))
            else:
                if h:
                    hit=new_shape(h,q,rr)
                    if hit is None:
                        bs=tuple(a for a,n in zip(PRIMES,rs) if a<=h and (n+h)%a==0)+(q,)
                        children.append(leaf(h,bs,rr))
                        continue
                    updates.append(hit)
                children.append(visit(updates,rr))
        return pos
    rs=(0,)*PRIMES.index(p)+((-k)%p,)
    hit=new_shape(k,p,rs)
    assert hit
    root=visit([hit],rs)
    return dict(p=p,k=k,root=root,nodes=nodes,leaves=leaves),counts


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('--p',type=int,default=31)
    parser.add_argument('--k',type=int,default=30)
    parser.add_argument('--qmax',type=int,default=433)
    args=parser.parse_args()
    start=monotonic()
    tree,counts=build(args.p,args.k,args.qmax)
    path=Path(__file__).resolve().with_name(f'dual_tree_p{args.p}_k{args.k}.json')
    path.write_bytes((json.dumps(tree,separators=(',',':'))+'\n').encode())
    print(f'{path.name} {len(tree["nodes"])} nodes, {sum(counts.values())} rejections '
          f'{dict(counts)}; {len(tree["leaves"])} unique leaves, {path.stat().st_size} bytes '
          f'in {monotonic()-start:.2f}s',flush=True)
