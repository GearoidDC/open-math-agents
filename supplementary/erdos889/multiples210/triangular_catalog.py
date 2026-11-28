"""Export and independently replay triangular exponent witnesses for the harder first offsets."""
import argparse
import json
from math import prod
from pathlib import Path
from time import monotonic

from triangular_sample import build

HERE=Path(__file__).resolve().parent


def primes(n):
    sieve=bytearray([1])*(n+1)
    sieve[:2]=b"\0\0"
    for d in range(2,n+1):
        if sieve[d]:
            yield d
            for a in range(d*d,n+1,d):
                sieve[a]=0


def logs(q):
    for generator in range(1,q):
        values={}
        x=1
        for exponent in range(q-1):
            if x in values: break
            values[x]=exponent
            x=x*generator%q
        if len(values)==q-1:
            return values
    raise ValueError(q)


def replay(cert, prime_list, books):
    p,k,bs,rows=cert
    assert p in prime_list and 0<k<p and len(rows)==len(bs)
    assert sorted(bs)==[q for q in prime_list if k%q==0]+[p]
    weights=[(b**1024).bit_length()-1 for b in bs]
    for i,(h,m,cols,t,witnesses) in enumerate(rows):
        assert h>0 and m>0
        N=h*m
        for q,w in witnesses:
            assert q<p and q in prime_list and k%q and (w*(q-1))%N==0
            if q not in books:
                books[q]=logs(q)
        def total(b):
            return sum(w*books[q][b%q] for q,w in witnesses)%N
        assert cols==[total(b) for b in bs] and total(k)==t
        assert cols[i]==h%N and all(v==0 for v in cols[i+1:])
    visited=0
    survivors=[]
    def walk(es,room):
        nonlocal visited
        visited+=1
        i=len(es)
        if i==len(bs):
            survivors.append(es)
            return
        h,m,cols,t,_=rows[i]
        delta=(t-sum(c*e for c,e in zip(cols,es)))%(h*m)
        if delta%h: return
        first=1+(delta//h-1)%m
        for e in range(first,room//weights[i]+1,m):
            walk(es+[e],room-weights[i]*e)
    walk([],650918*1024-1)
    return visited,survivors


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--min",type=int,default=101)
    parser.add_argument("--max",type=int,default=443)
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    dest=HERE/f"triangular-catalog-{args.min}-{args.max}.json"
    survey=json.loads((HERE/"exponent-offset-survey.json").read_text())["ranges"][0]["surviving_offsets_by_prime"]
    pairs=[(int(p),k) for p,ks in survey.items() if args.min<=int(p)<=args.max for k in ks]
    start=monotonic()
    if args.replay:
        certs=json.loads(dest.read_text())
    else:
        certs=[]
        for p,k in pairs:
            bs,rows,_,tuples=build(p,k)
            assert not tuples
            certs.append([p,k,list(bs),rows])
    assert pairs==[(p,k) for p,k,_,_ in certs]
    seen=0
    prime_list=list(primes(args.max))
    books={}
    for cert in certs:
        visited,found=replay(cert,prime_list,books)
        assert not found, (cert[0:2],found)
        seen+=visited
    if not args.replay:
        dest.write_text(json.dumps(certs,separators=(",",":")))
    print(len(certs),"complete families;",seen,"exponent prefixes;",round(monotonic()-start,1),"seconds")
