"""Replay the exported low-prime forest using integer arithmetic and no lattice or certificate generator."""
import ast
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import isqrt,prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
PS=tuple(n for n in range(2,2001) if all(n%d for d in range(2,isqrt(n)+1)))
counts=Counter()


@cache
def logs(q):
    for g in range(1,q):
        t=1
        lookup={}
        for e in range(q-1):
            if t in lookup: break
            lookup[t]=e
            t=t*g%q
        if len(lookup)==q-1: return lookup
    raise ValueError(q)


def linear(bs,rs,d,N,rows):
    assert N>0 and len({q for q,_ in rows})==len(rows)
    for q,w in rows:
        assert q in rs and q not in bs and (rs[q]+d)%q and w>=0 and (q-1)*w%N==0
    cs=[sum(w*logs(q)[b%q] for q,w in rows)%N for b in bs]
    t=sum(w*logs(q)[(rs[q]+d)%q] for q,w in rows)%N
    return cs,t


def check_shape(d,bs,rs,m,ws):
    v=d
    assert m>1 and len(ws)==len(bs)
    for i,(b,(h,rows)) in enumerate(zip(bs,ws)):
        e=0
        while not v%b:
            v//=b
            e+=1
        assert e<m and h>0
        N=h*m
        cs,t=linear(bs,rs,d,N,rows)
        assert cs==[h%N if i==j else 0 for j in range(len(bs))] and t==h*e%N
    assert v==1


@cache
def residue_table(q,second):
    return [(pow(z,12,q),(z**8-z**4+1 if second else z**4+1)%q) for z in range(q)]


def smooth_panel(rs,d,second,text):
    # The serialized syntax is a pair of lists of integers and pairs.
    assert text[0]=='⟨' and text[-1]=='⟩'
    support,pairs=ast.literal_eval("("+text[1:-1]+")")
    assert len(support)==len(set(support)) and all(q in PS and q<=2*d for q in support)
    for q in PS:
        if q>2*d: break
        if q in support or q in rs and (rs[q]+2*d)%q: continue
        assert all(f or (q in rs and (d*u-rs[q]-d)%q) for u,f in residue_table(q,second))
    if set(support)<={2}: return
    lookup=dict(pairs)
    for k in range(1,len(support)+1):
        for subset in combinations(support,k):
            v=prod(subset)
            q=lookup[v]
            assert q in rs and q not in support and q!=2
            vchar=pow(v,(q-1)//2,q)
            assert all((d*u-rs[q]-d)%q or pow(f,(q-1)//2,q)!=vchar for u,f in residue_table(q,second))


def check(p,k,rs,used,node):
    tag=node[0]
    counts[tag]+=1
    if tag=="successor":
        assert k==1 and p<=10**20
        return
    if tag=="split":
        _,q,children=node
        assert q==PS[len(rs)] and len(children)==q
        counts["edges"]+=q
        for h,child in enumerate(children):
            rr={**rs,q:(-h)%q}
            if child[0]=="auto":
                counts["auto"]+=1
                old=child[1]
                assert (h==1 and q<=10**20) or (old==used[h] and h<old<q and (rs[old]+h)%old==0)
            else:
                check(p,k,rr,{**used,**({h:q} if h else {})},child)
        return
    d,bs=node[1:3]
    assert 0<d<max(bs) and max(bs)>=31 and [q for q,r in rs.items() if not (r+d)%q]==bs
    assert all(q<=d for q in bs[:-1]) and max(rs)>=d
    if tag=="dual":
        c=node[3]
        N,H=c["modulus"],c["scale"]
        assert H>0 and N%H==0
        cs,t=linear(bs,rs,d,N,c["weights"])
        if c["kind"]=="inconsistent":
            assert not any(cs) and t==c["rhs"]!=0
        else:
            assert c["kind"]=="exponent" and c["base"] in bs
            assert cs==[H%N if b==c["base"] else 0 for b in bs] and t==H*c["rhs"]
            limit=(1024*650918-1)//((c["base"]**1024).bit_length()-1)
            assert 1+(c["rhs"]-1)%(N//H)>limit
        return
    if tag=="primitive":
        _,_,_,m,pair,ws=node
        check_shape(d,bs,rs,m,ws)
        assert len(pair)==2 and pair[0]!=pair[1]
        for index in pair:
            assert 4<=index<=900 and index%4==0 and m%(index//2)==0 and (m//(index//2))%2==1
            for q in (v for v in PS if v<=index and index%v==0 and v!=2):
                assert q in (3,5,7,11,13)
            assert all(q in rs and (rs[q]+2*d)%q for q in PS if q<=2*d and (q-1)%index==0)
        return
    check_shape(d,bs,rs,12,node[3])
    if tag=="small":
        assert p in (31,37) and d<=30
    elif tag=="gap":
        assert all(q in rs and (rs[q]+2*d)%q for q in PS if q<=2*d and q%8==1)
    else:
        assert tag=="character"
        smooth_panel(rs,d,False,node[4])
        smooth_panel(rs,d,True,node[5])


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    forest=json.loads((HERE/"primitive-forest.json").read_text())
    survey=json.loads((HERE/"exponent-offset-survey.json").read_text())["ranges"][0]["surviving_offsets_by_prime"]
    assert [(p,k) for p,k,_ in forest]==[(int(p),k) for p,ks in survey.items() for k in ks]
    for q in (3,5,7,11,13):
        assert all(sum(pow(t,i,q*q) for i in range(q))%(q*q) for t in range(q*q))
    for p,k,node in forest:
        assert p in PS and 0<k<p
        rs={q:0 for q in PS if q<p}
        rs[p]=(-k)%p
        check(p,k,rs,{k:p},node)
    print(len(forest),"complete first-offset families",dict(counts))
