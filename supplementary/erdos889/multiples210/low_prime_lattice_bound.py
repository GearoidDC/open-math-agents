"""Bound surviving small-prime exponent tuples by exact integer congruence lattices.

All arithmetic in the proof of the bound is integral; this is a Python survey.
The lattice is simultaneously intersected with every discrete-log equation
modulo q-1 for all primes q<p outside the entire original support.
"""
from functools import cache
from itertools import combinations, permutations
from math import factorial, gcd, prod
from time import perf_counter

from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors, log_table, run_prime

BITS=650918
EXCLUDED31={1,2,3,4,5,8,9,10,13,15,16,17,19,20,23,25,27,29}


def combine(B, i, j, a, b):
    """Unimodularly replace a column pair (a,b) by (gcd(a,b),0)."""
    if a and b % a == 0:
        B[j]=[y-(b//a)*x for x,y in zip(B[i],B[j])]
        return a
    if not a:
        B[i],B[j]=B[j],B[i]
        return b
    g=gcd(a,b)
    a1,b1=a//g,b//g
    alpha=pow(a1,-1,abs(b1)) if abs(b1)>1 else 0
    beta=(1-alpha*a1)//b1
    B[i],B[j]=([alpha*x+beta*y for x,y in zip(B[i],B[j])],
               [-b1*x+a1*y for x,y in zip(B[i],B[j])])
    return g


def hermite(B):
    B=[r.copy() for r in B]
    for i in range(len(B)):
        for j in range(i+1,len(B)):
            if B[j][i]:
                combine(B,i,j,B[i][i],B[j][i])
        if B[i][i]<0:
            B[i]=[-x for x in B[i]]
        assert B[i][i]>0
        for j in range(i):
            m=B[j][i]//B[i][i]
            if m:
                B[j]=[x-m*y for x,y in zip(B[j],B[i])]
    return B


def add_equation(B, origin, coeffs, modulus, target):
    """Intersect origin+rowspan_Z(B) with coeffs·e=target modulo modulus.

    Return (new_basis, new_origin) or None if the intersection is empty.
    """
    B=[row.copy() for row in B]
    residual=(target-sum(a*b for a,b in zip(coeffs,origin)))%modulus
    col=[sum(a*b for a,b in zip(coeffs,row))%modulus for row in B]
    if not any(col):
        return None if residual else (B,origin.copy())
    a=col[0]
    for j,b in enumerate(col[1:],1):
        if b:
            a=combine(B,0,j,a,b)
    g=gcd(a,modulus)
    if residual%g:
        return None
    step=modulus//g
    multiplier=(residual//g)*pow(a//g,-1,step)%step
    new_origin=[u+multiplier*v for u,v in zip(origin,B[0])]
    B[0]=[step*v for v in B[0]]
    H=hermite(B)
    assert (sum(a*b for a,b in zip(coeffs,new_origin))-target)%modulus==0
    assert all(sum(a*b for a,b in zip(coeffs,row))%modulus==0 for row in H)
    return H,new_origin


@cache
def _row(bases,q):
    return tuple(log_table(q)[r%q] for r in bases)


def affine_lattice(bases, rows):
    """Solve prod(b**e_b) == residue (mod q) for positive exponents e_b.

    Returns a row HNF and a representative for all the logarithmic
    congruences; intersect the coset with positive exponents when enumerating.
    """
    bases=tuple(bases)
    d=len(bases)
    B=[[int(i==j) for j in range(d)] for i in range(d)]
    origin=[0]*d
    constraints=[]
    for q,target in rows:
        assert q>=2 and factors(q)==(q,)
        target%=q
        if q in bases:
            if target: return None
            continue
        if not target: return None
        if q==2: continue
        c=_row(bases,q)
        t=log_table(q)[target]
        m=q-1
        constraints.append((c,m,t))
        new=add_equation(B,origin,c,m,t)
        if new is None: return None
        B,origin=new
        for i,row in enumerate(B):
            lift=origin[i]//row[i]
            if lift:
                origin=[v-lift*w for v,w in zip(origin,row)]
    assert all((sum(v*w for v,w in zip(c,origin))-t)%m==0 for c,m,t in constraints)
    assert all(sum(v*w for v,w in zip(c,row))%m==0 for c,m,_ in constraints for row in B)
    return B,origin


@cache
def log_weight(b):
    return (b**1024).bit_length()-1


def build_lattice(bases,qs):
    d=len(bases)
    B=[[int(i==j) for j in range(d)] for i in range(d)]
    index=1
    constraints=[]
    for q in qs:
        if q in bases or q==2:
            continue
        c=[log_table(q)[r%q] for r in bases]
        m=q-1
        constraints.append((c,m))
        col=[sum(a*b for a,b in zip(c,row))%m for row in B]
        if not any(col):
            continue
        a=col[0]
        for j,b in enumerate(col[1:],1):
            if b:
                a=combine(B,0,j,a,b)
        step=m//gcd(a,m)
        B[0]=[step*v for v in B[0]]
        index*=step
        B=hermite(B)
    assert index==prod(row[i] for i,row in enumerate(B))
    assert all(not sum(a*b for a,b in zip(c,row))%m for c,m in constraints for row in B)
    return B


@cache
def cap(b):
    # b^1024 >= 2^floor(log2(b^1024)), so x<2^BITS and b^e<=x
    # imply e * floor(log2(b^1024)) < 1024*BITS.
    low=log_weight(b)
    return (1024*BITS-1)//low


def val(k,b):
    e=0
    while k%b==0:
        k//=b
        e+=1
    return e


def simplex(M,ws):
    """Count bounded weighted nonnegative tuples by boxes and simplex volume.

    The disjoint rectangular boxes with lower corners (w_i*j_i) fit inside
    the scaled simplex of budget M+sum(w_i). Slice coarse directions exactly.
    """
    if M<0: return 0
    ws=tuple(w for w in ws if w<=M)
    if len(ws)<=1:
        return 1+M//ws[0] if ws else 1
    largest=max(ws)
    if M//largest<32:
        rest=list(ws)
        rest.remove(largest)
        return sum(simplex(M-i*largest,rest) for i in range(1+M//largest))
    options=[1+M//w for w in ws]
    cap0=prod(options)
    best=cap0
    for d in range(2,len(ws)+1):
        for axes in combinations(range(len(ws)),d):
            widths=[ws[i] for i in axes]
            cells=(M+sum(widths))**d//(factorial(d)*prod(widths))
            best=min(best,cells*(cap0//prod(options[i] for i in axes)))
    return best


def bounds(k,bases,B,origin=None):
    best=None
    if origin is None:
        origin=[val(k,r) for r in bases]
    for perm in permutations(range(len(bases))):
        H=hermite([[r[i] for i in perm] for r in B])
        periods=[H[i][i] for i in range(len(bases))]
        options=[]
        for j,i in enumerate(perm):
            period=periods[j]
            if j==0:
                # All bases divide n+k, so exponents lie in [1,cap].
                first=1+(origin[i]-1)%period
                opts=max(0,1+(cap(bases[i])-first)//period)
            else:
                opts=(cap(bases[i])-1)//period+1
            options.append(opts)
        count=prod(options)
        if count:
            bs=[bases[i] for i in perm]
            logs=[log_weight(b) for b in bs]
            first=1+(origin[perm[0]]-1)%periods[0]
            budget=1024*BITS-1-sum(logs)-(first-1)*logs[0]
            count=min(count,simplex(budget,[w*h for w,h in zip(logs,periods)]))
        if best is None or count<best[0]:
            best=(count,tuple(bases[i] for i in perm),periods,options)
        if count==0:
            break
    return best


def main():
    start=perf_counter()
    primes=primes_up_to(443)
    rows=[]
    for p in primes:
        if p<31: continue
        alive=run_prime(p, powers=True,return_live=True)
        alive=[k for k in alive if k>1 and (p!=31 or k not in EXCLUDED31)]
        lat={}
        for k in alive:
            bases=(*factors(k),p)
            if bases not in lat:
                lat[bases]=build_lattice(bases,[q for q in primes if q<p])
            res=bounds(k,bases,lat[bases])
            rows.append((res[0],p,k,res[1],res[2],res[3]))
        print(f"p={p} families={len(alive)}, triangular upper={sum(r[0] for r in rows if r[1]==p)}",flush=True)
    ranked=sorted(rows,reverse=True)
    print(f"total={sum(r[0] for r in rows)}, input rows={len(rows)}, nonempty={sum(bool(r[0]) for r in rows)}")
    for row in ranked[:20]: print(row)
    print(f"seconds={perf_counter()-start:.3f}")


if __name__=="__main__":
    main()
