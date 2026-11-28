"""Emit a bit-packed certificate for the optimal primorial cutoff at 650917 bits."""
from pathlib import Path
from math import isqrt
from exceptional_rank_survey import primes_up_to

FC = Path(__file__).resolve().parents[1] / "formal-conjectures"
CAP = 650917
primes = primes_up_to(500000)
product = 1
for i,p in enumerate(primes):
    product *= p
    if product.bit_length() > CAP:
        ceiling = p
        primes = primes[:i+1]
        break
assert (product//ceiling).bit_length() <= CAP < product.bit_length()
trial = isqrt(ceiling)
small = [p for p in primes if p<=trial]
large = primes[len(small):]
blocks = [small] + [large[i:i+128] for i in range(0,len(large),128)]

def emit(path, lines):
    (FC / (path+".lean")).write_bytes(("\n".join(lines)+"\n").encode())

def balanced(parts):
    if len(parts)==1: return parts[0]
    i=len(parts)//2
    lo,mid,a,ha=balanced(parts[:i])
    mid2,hi,b,hb=balanced(parts[i:])
    assert mid==mid2
    return (lo,hi,f"({a} * {b})",
           f"(join (lo:={lo}) (mid:={mid}) (hi:={hi}) (by decide) (by decide) {ha} {hb})")

groups=[]
lo=0
for start in range(0,len(blocks),37):
    index=start//37
    module=f"E889PrimorialBlocks{index}"
    prefix=f"Group{index}"
    lines=["import E889PrimorialCertificate","",
        "/-! Increasing prime blocks for the first-missing-prime bound. -/",
        f"namespace Erdos889.PrimorialCertificate.{prefix}",
        "set_option maxRecDepth 12000","set_option maxHeartbeats 0",""]
    entries=[]
    for j,xs in enumerate(blocks[start:start+37],start):
        v=0
        last=lo
        for b,x in enumerate(xs):
            gap=x-last
            assert 0<gap<256
            v += gap<<(8*b)
            last=x
        hi=xs[-1]
        lines += [f"private def xs{j} := readGaps {len(xs)} {lo} 0x{v:x}",
             f"private theorem b{j} : Block {lo} {hi} xs{j}.prod := by"]
        if j:
            lines += [f"  exact batch (t:={trial}) xs{j} (by decide) (by decide +kernel) (by decide +kernel)",
                      "    (by decide) (by decide +kernel)",""]
        else:
            lines += [f"  exact of_list xs{j} (by decide +kernel) (by decide +kernel) (by decide +kernel)",""]
        entries.append((lo,hi,f"xs{j}.prod",f"b{j}"))
        lo=hi
    l,u,w,proof=balanced(entries)
    lines += [f"def value := {w}", f"theorem cert : Block {l} {u} value :=", f"  {proof}","",
              f"end Erdos889.PrimorialCertificate.{prefix}",
              f"#print axioms Erdos889.PrimorialCertificate.{prefix}.cert"]
    emit(module,lines)
    groups.append((l,u,f"{prefix}.value",f"{prefix}.cert"))

l,u,w,proof=balanced(groups)
lines=[*(f"import E889PrimorialBlocks{i}" for i in range(len(groups))), "",
    "/-! A product of distinct primes reaches the solution-size bound at 451793. -/",
    "namespace Erdos889.PrimorialCertificate","set_option maxRecDepth 16000",
    "set_option maxHeartbeats 0","set_option exponentiation.threshold 700000","",
    f"private def whole := {w}", f"private theorem cert : Block {l} {u} whole :=",
    f"  {proof}", "", f"theorem threshold : 2^{CAP} < primorial {u} :=",
    f"  lt_of_lt_of_le (by decide +kernel : 2^{CAP} < whole) (le_primorial cert)", "",
    "theorem first_missing {n : ℕ} (pos : 0<n) (upper : n<2^650917) :",
    f"    ∃ p : ℕ, p.Prime ∧ p≤{u} ∧ ¬p∣n ∧ ∀ q : ℕ, q.Prime → q<p → q∣n := by",
    "  obtain ⟨p,pp,_,miss,first⟩ := MissingPrimeCap.first_missing pos upper",
    "  refine ⟨p,pp,?_,miss,first⟩", "  by_contra! bad",
    f"  have sub : Nat.primesLE {u} ⊆ n.primeFactors := by",
    "    intro q h", "    obtain ⟨le,pq⟩ := Nat.mem_primesLE.mp h",
    "    exact Nat.mem_primeFactors.mpr ⟨pq,first q pq (le.trans_lt bad),pos.ne'⟩",
    f"  have div : primorial {u} ∣ n := by",
    "    rw [primorial_eq_prod_primesLE]",
    "    exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)",
    "  exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos div)) (upper.trans threshold)",
    "", "end Erdos889.PrimorialCertificate", "#print axioms Erdos889.PrimorialCertificate.first_missing"]
emit("E889SharperMissingPrime",lines)
print(f"{len(blocks)} blocks, {len(groups)} modules, {len(primes)} primes, final prime {u}")