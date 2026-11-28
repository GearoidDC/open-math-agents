"""Export explicit terminal witnesses and all children for the 2,071 residual root classes."""
from collections import Counter
from dataclasses import asdict
from math import gcd,lcm
import json
from pathlib import Path

from dual_certificates import dual_certificate,verify
from emit_cyclo_prime import panel_text
from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES,lift,new_shape
from survey_cyclotomic_characters import character_cut
from survey_primitive_factors import indices,candidate
from survey_twelfth import target,old_indices
from survey_zero_enumeration import projection
from valuation_power import witnesses

HERE=Path(__file__).resolve().parent


def export(p,k):
    def dual(d,bs,rs):
        cert=dual_certificate(bs,rs,d)
        assert cert and verify(cert,bs,rs,d,tuple(cap(b) for b in bs))
        assert cert.kind!="nonunit"
        return ["dual",d,bs,asdict(cert)]
    def visit(shapes,rs):
        idx=len(rs)-1
        for d,bs,origin in shapes:
            periods=projection(bs,idx)
            if any(1+(v-1)%m>cap(b) for b,v,m in zip(bs,origin,periods)):
                return dual(d,bs,rs)
            es=target(d,bs)
            if not es: continue
            m=gcd(*periods,*(v-e for v,e in zip(origin,es)))
            if m>max(es):
                pair=[]
                for v in reversed(indices(m,False)):
                    if all(i<len(rs) and (rs[i]+2*d)%q for i,q in candidate(d,v)):
                        pair.append(v)
                        if len(pair)==2: break
                if len(pair)==2:
                    power=lcm(*pair)//2
                    if power<=max(es): power=m
                    assert all(2*power%i==0 and power%i for i in pair)
                    return ["primitive",d,bs,power,pair,witnesses(d,bs,rs,power)]
            if m%12: continue
            if (p in (31,37) and d<=30):
                return ["small",d,bs,witnesses(d,bs,rs,12)]
            if all(i<len(rs) and (rs[i]+2*d)%PRIMES[i] for i in old_indices(d)):
                return ["gap",d,bs,witnesses(d,bs,rs,12)]
            if character_cut(d,rs):
                return ["character",d,bs,witnesses(d,bs,rs,12),
                        panel_text(d,rs,1),panel_text(d,rs,2)]
        q=PRIMES[len(rs)]
        assert q<=499
        old={d:bs[-1] for d,bs,_ in shapes}
        children=[]
        for h in range(q):
            if h==1 or h in old:
                children.append(["auto",old.get(h,0)])
                continue
            a=(-h)%q
            child=(*rs,a)
            active=[]
            for d,bs,origin in shapes:
                u=lift(bs,origin,idx+1,a+d)
                if u is None:
                    children.append(dual(d,bs,child))
                    break
                active.append((d,bs,u))
            else:
                if h:
                    hit=new_shape(h,q,child)
                    if hit is None:
                        bs=tuple(v for i,v in enumerate(PRIMES[:len(rs)]) if v<=h and (rs[i]+h)%v==0)+(q,)
                        children.append(dual(h,bs,child))
                        continue
                    active.append(hit)
                children.append(visit(active,child))
        return ["split",q,children]
    if k==1: return ["successor"]
    root=(0,)*PRIMES.index(p)+((-k)%p,)
    return visit([new_shape(k,p,root)],root)


if __name__=="__main__":
    start=json.loads((HERE/"exponent-offset-survey.json").read_text())["ranges"][0]["surviving_offsets_by_prime"]
    counts=Counter()
    def tally(node):
        counts[node[0]]+=1
        if node[0]=="split":
            counts["edges"]+=len(node[2])
            for child in node[2]: tally(child)
    forest=[]
    for key,ks in start.items():
        p=int(key)
        for k in ks:
            node=export(p,k)
            tally(node)
            forest.append([p,k,node])
    assert (len(forest),counts["primitive"],counts["split"],counts["edges"])==(2071,1981,110,6096)
    path=HERE/"primitive-forest.json"
    path.write_text(json.dumps(forest,separators=(",",":")))
    print(len(forest),dict(counts),path.stat().st_size,"bytes")
