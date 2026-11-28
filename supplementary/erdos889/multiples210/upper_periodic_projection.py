"""Verify the tightened upper projections using whole periodic integer pages.

Each multiple-precision addition computes dot products for 4096 ordinary
integer bases together. No residue table is indexed separately per prime.
"""
from math import isqrt
from time import perf_counter

import numpy as np

from banded_projective_survey import logarithms
from exceptional_rank_survey import primes_up_to


def geometry(primes, ell):
    upper=451793
    small=np.array([p for p in primes if p<=isqrt(upper)])
    bases=np.array([p for p in primes if p>isqrt(upper)])
    dim=next(i for i in range(1,100) if ell**i >= 2**44)
    qs=[p for p in bases.tolist() if p%ell==1][:len(small)+dim]
    logs=[logarithms(q,ell) for q in qs]
    mat=np.array([r[small%q] for q,r in zip(qs,logs)])
    weights=np.eye(len(qs),dtype=np.int32)
    for j in range(len(small)):
        pivot=j+int(np.flatnonzero(mat[j:,j])[0])
        mat[[j,pivot]]=mat[[pivot,j]]
        weights[[j,pivot]]=weights[[pivot,j]]
        inverse=pow(int(mat[j,j]),-1,ell)
        mat[j]=mat[j]*inverse%ell
        weights[j]=weights[j]*inverse%ell
        c=mat[j+1:,j,None].copy()
        mat[j+1:]=(mat[j+1:]-c*mat[j])%ell
        weights[j+1:]=(weights[j+1:]-c*weights[j])%ell
    weights=weights[len(small):]
    return bases, qs, logs, weights


def test(primes, ell, width=4096):
    upper=451793
    bases,qs,logs,weights=geometry(primes,ell)
    dim=len(weights)
    expected=weights @ np.array([r[bases%q] for q,r in zip(qs,logs)])
    assert len(qs)*(ell-1)**2 < 65536
    periodic=[]
    for q,row in zip(qs,logs):
        data=row.astype('<u2').tobytes()
        periodic.append(int.from_bytes(data*((width+q-2)//q+1),'little'))
    mask=(1<<(16*width))-1
    start=perf_counter()
    muls=0
    count=0
    coeffs=weights.tolist()
    for lo in range(0,upper+1,width):
        first,last=np.searchsorted(bases,[lo,lo+width])
        slots=bases[first:last]-lo
        raw=[(t>>(16*(lo%q)))&mask for t,q in zip(periodic,qs)]
        for k,w in enumerate(coeffs):
            dot=sum(a*v for a,v in zip(w,raw) if a)
            lanes=np.frombuffer(dot.to_bytes(2*width,'little'),dtype='<u2')
            assert np.array_equal(lanes[slots],expected[k,first:last])
            muls+=sum(int(a!=0) for a in w)
            count+=len(slots)
    print(ell,'rows',len(qs),'dimensions',dim,'prime coordinates',count,
          'packed scalar products',muls,'time',round(perf_counter()-start,3),flush=True)


if __name__=='__main__':
    primes=primes_up_to(451793)
    for order in [5,7,11,13,17]:
        test(primes,order)
