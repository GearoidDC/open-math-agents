"""Write a combined Lean certificate for offsets 2 through 29 at the prime 37."""
from math import prod

from emit_dual_tree_lean import FC, PRIMES
from short_twelfth_tree import characters, cut
from survey_twelfth import target


def vector(values):
    return "!["+",".join(map(str,values))+"]"


def rows(values):
    return "["+",".join(f"({p},{r})" for p,r in values)+"]"


if __name__=="__main__":
    primes=PRIMES[:PRIMES.index(37)+1]
    D=prod(primes)
    prior=D//37
    out=["import E889PackedTwelfth","","/-! Direct twelfth-power certificates at the prime 37. -/",
         "namespace Erdos889.ShortPacket37","open PowerResidues ResidueBranches",
         "set_option maxHeartbeats 0","set_option maxRecDepth 20000",""]
    for k in range(2,30):
        R=prior*((-k*pow(prior,-1,37))%37)
        d,q,bs,qs=cut(R,D,37)
        assert d==k and q==37
        r3=rows(characters(qs,R,k,bs,3)[0])
        r4=rows(characters(qs,R,k,bs,4)[0])
        out += [f"private def p{k} : Packet {len(bs)} := ⟨{k},37,{R},{vector(bs)},{vector(target(k,bs))},{r3},{r4}⟩",
                f"theorem closed{k} : EmptyClass {D} {R} :=",
                f"  (p{k}).close37 (by decide +kernel) (by decide) (by decide) (by decide)",""]
    out+=["end Erdos889.ShortPacket37","#print axioms Erdos889.ShortPacket37.closed29",""]
    (FC/"E889PackedRoot37.lean").write_bytes("\n".join(out).encode())
