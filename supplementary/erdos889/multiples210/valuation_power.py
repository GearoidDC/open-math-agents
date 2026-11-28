"""Build and replay isolating log rows for a common exponent at a first-hit residue."""
from functools import cache
from math import gcd,prod

from dual_certificates import log_rows,_groups,_local,_merge
from emit_dual_tree_lean import FC,PRIMES
from exponent_rank_pilot import log_table
from recursive_offset_sieve import new_shape
from survey_twelfth import target
from survey_zero_enumeration import projection


@cache
def isolate(bases,qs,coord,m):
    from dual_certificates import LogRow
    groups=_groups([LogRow(q,q-1,tuple(log_table(q)[b%q] for b in bases),0) for q in qs])
    parts=[c for ell,group in groups.items() if m%ell==0 for c in _local(bases,group,coord)]
    cert=_merge(parts)
    assert cert.modulus%(cert.scale*m)==0
    N=cert.scale*m
    terms=tuple((q,w%N) for q,w in cert.weights if w%N)
    assert all((q-1)*w%N==0 for q,w in terms)
    for j,b in enumerate(bases):
        col=sum(w*log_table(q)[b%q] for q,w in terms)%N
        assert col==(cert.scale if j==coord else 0)%N
    return cert.scale,terms


def witnesses(d,bs,rs,m):
    expected=target(d,bs)
    assert expected and max(expected)<m
    qs=tuple(row.q for row in log_rows(bs,rs,d))
    actual=dict(zip(PRIMES,rs))
    rows=[]
    for i,e in enumerate(expected):
        h,ws=isolate(tuple(bs),qs,i,m)
        N=h*m
        assert sum(w*log_table(q)[(actual[q]+d)%q] for q,w in ws)%N==h*e%N
        rows.append((h,ws))
    return rows


if __name__=="__main__":
    p,k=67,65
    qs=PRIMES[:PRIMES.index(p)+1]
    rs=(0,)*(len(qs)-1)+((-k)%p,)
    d,bs,origin=new_shape(k,p,rs)
    m=gcd(*projection(bs,len(rs)-1),*(a-b for a,b in zip(origin,target(d,bs))))
    ws=witnesses(d,bs,rs,m)
    D=prod(qs)
    R=(D//p)*((-k*pow(D//p,-1,p))%p)
    bs_text="({"+",".join(map(str,bs))+"} : Finset ℕ)"
    cases=[f"if b={b} then ⟨{h},["+",".join(f"({q},{w})" for q,w in weights)+"]⟩ else "
           for b,(h,weights) in zip(bs,ws)]
    out=["import E889ValuationPower","","/-! An actual maximal common power at the prime 67. -/",
         "namespace Erdos889.ValuationPower.P67K65","set_option maxHeartbeats 0",
         "private def ws (b : ℕ) : Witness := "+"".join(cases)+"default",
         f"theorem shape {{n : ℕ}} (sol : v_l 1 n=1) (res : Nat.ModEq {D} n {R}) :",
         f"    ∃ z : ℕ, n+65=65*z^{m} := by",
         f"  have sup := GcdSupport.explicit (q:=67) (d:=65) sol res (by decide) (by decide) (by decide)",
         f"    (by decide) (by decide) (by decide +kernel) (by decide) {bs_text} (by decide +kernel) (by decide +kernel)",
         f"  exact of_residue res (by decide) {bs_text} sup (by decide +kernel) ws (by decide +kernel)",
         "end Erdos889.ValuationPower.P67K65","#print axioms Erdos889.ValuationPower.P67K65.shape",""]
    (FC/"E889ValuationPowerDemo.lean").write_bytes("\n".join(out).encode())
    print(bs,m,[(h,len(v)) for h,v in ws])
