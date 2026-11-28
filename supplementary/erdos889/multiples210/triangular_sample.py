"""Find triangular logarithm identities and enumerate their admissible exponents."""
from math import prod
from pathlib import Path
import sys
from dual_certificates import LogRow, _groups, _local, _merge
from exponent_rank_pilot import factors, log_table
from exceptional_rank_survey import primes_up_to
from low_prime_lattice_bound import build_lattice, log_weight
from low_prime_lattice_enumeration import choose, exponents

def build(p,k):
    qs=[q for q in primes_up_to(p-1) if k%q and q>2]
    bases=(*factors(k),p)
    bs,H,o=choose(k,bases,build_lattice(bases,primes_up_to(p-1)))
    rows=[]
    for j in range(len(bs)):
        active=bs[j:]
        pool=_groups(LogRow(q,q-1,tuple(log_table(q)[b%q] for b in active),0) for q in qs)
        plans=[plan for group in pool.values() for plan in _local(active,group,0)]
        if plans:
            cert=_merge(plans)
            h,N,ws=cert.scale,cert.modulus,cert.weights
        else:
            h,N,ws=1,1,()
        cols=[sum(w*log_table(q)[b%q] for q,w in ws)%N for b in bs]
        assert cols[j]==h%N and all(c==0 for c in cols[j+1:])
        assert N//h==H[j][j]
        t=sum(w*log_table(q)[k%q] for q,w in ws)%N
        rows.append((h,N//h,cols,t,ws))
    terms=[]
    checks=[0]*(len(bs)+1)
    def visit(j,known,budget):
        checks[j]+=1
        if j==len(bs):
            terms.append(known)
            return
        h,m,cols,t,ws=rows[j]
        A=sum(c*e for c,e in zip(cols,known))
        delta=(t-A)%(h*m)
        if delta%h:return
        first=1+(delta//h-1)%m
        weight=log_weight(bs[j])
        for e in range(first, budget//weight+1,m):
            visit(j+1,known+(e,),budget-e*weight)
    visit(0,(),650918*1024-1)
    assert set(terms)==set(exponents(bs,H,o))
    return bs,rows,checks,terms

if __name__=="__main__":
    p,k=map(int,sys.argv[1:3])
    bs,rows,checks,terms=build(p,k)
    print("bases",bs,"prefixes",checks)
    for h,m,c,t,w in rows:print(h,m,c,t,w)
    for es in terms[:30]:
        seen={}
        hit=None
        for q in primes_up_to(5000):
            res=(prod(pow(b,e,q) for b,e in zip(bs,es))-k)%q
            d=(-res)%q
            if not d:continue
            if d in seen:hit=(d,seen[d],q);break
            seen[d]=q
        print(es,hit)