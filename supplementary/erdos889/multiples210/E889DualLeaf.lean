import E889AffineCombination
import E889ExponentBudget

/-! Directly check a weighted combination of modular logarithms at a
specified residue. The scale allows cancellation of nonunits, provided
the same factor is cancelled from the modulus. -/
namespace Erdos889.DualLeaf
open Finset

structure Row where
  q : ℕ
  g : ℕ
  w : ℕ
  rhs : ℕ
  logs : List (ℕ × ℕ)
  deriving DecidableEq

def coeff (r : Row) (b : ℕ) := (r.logs.lookup b).getD 0

def rowOK (D T N : ℕ) (s : Finset ℕ) (r : Row) : Bool :=
  let m := r.q-1
  decide (0<m ∧ r.q∣D ∧ N∣r.w*m ∧ Nat.ModEq r.q (r.g^m) 1 ∧
    (∀ a ∈ m.primeFactors, ¬Nat.ModEq r.q (r.g^(m/a)) 1) ∧
    Nat.ModEq r.q T (r.g^r.rhs) ∧ ∀ b ∈ s, Nat.ModEq r.q b (r.g^(coeff r b)))

private theorem equation {D T N x : ℕ} {s : Finset ℕ} {r : Row}
    (pos : 0<x) (sx : x.primeFactors ⊆ s) (res : Nat.ModEq D x T)
    (ok : rowOK D T N s r = true) :
    Nat.ModEq (r.q-1) (∑ b ∈ s, coeff r b * x.factorization b) r.rhs := by
  obtain ⟨hm,dq,_,ret,short,tar,logs⟩ := of_decide_eq_true ok
  apply AffineCharacter.row s (coeff r) pos sx (res.of_dvd dq) hm (z:=r.g) (t:=1)
  · apply AffineCharacter.order_verified hm
    · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
    · intro a h
      simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using short a h
  · simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr tar
  · intro b hb
    simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr (logs b hb)

structure Cert where
  rows : List Row
  scale : ℕ
  modulus : ℕ
  base : ℕ
  rhs : ℕ
  bound : ℕ

def total (c : Cert) (b : ℕ) := ∑ r ∈ c.rows.toFinset, r.w * coeff r b
def target (c : Cert) := ∑ r ∈ c.rows.toFinset, r.w * r.rhs

def valid (c : Cert) (D T : ℕ) (s : Finset ℕ) : Bool :=
  let N := c.scale*c.modulus
  c.rows.all (rowOK D T N s) &&
  (if c.base=0 then
    decide ((∀ b ∈ s, Nat.ModEq N (total c b) 0) ∧ ¬Nat.ModEq N (target c) 0)
   else
    decide (0<c.scale ∧ c.base∈s ∧ 650918*1024 ≤ Nat.log 2 (c.base^1024)*(c.bound+1) ∧
      (∀ b ∈ s, Nat.ModEq N (total c b) (if b=c.base then c.scale else 0)) ∧
      Nat.ModEq N (target c) (c.scale*c.rhs) ∧
      (c.bound < c.rhs % c.modulus ∨ (c.rhs % c.modulus=0 ∧ c.bound<c.modulus))))

theorem rejects (c : Cert) {x D T : ℕ} {s : Finset ℕ} (pos : 0<x)
    (sx : x.primeFactors=s) (res : Nat.ModEq D x T) (cap : x < 2^650918)
    (ok : valid c D T s = true) : False := by
  unfold valid at ok
  obtain ⟨checks,last⟩ := Bool.and_eq_true_iff.mp ok
  have every (r : Row) (hr : r ∈ c.rows.toFinset) := List.all_eq_true.mp checks r (List.mem_toFinset.mp hr)
  have h := AffineCharacter.combine c.rows.toFinset s coeff x.factorization Row.rhs
    (fun r => r.q-1) Row.w (c.scale*c.modulus)
    (fun r hr => equation pos sx.le res (every r hr))
    (fun r hr => (of_decide_eq_true (every r hr)).2.2.1)
  change Nat.ModEq _ (∑ b ∈ s, total c b * x.factorization b) (target c) at h
  by_cases zero : c.base=0
  · rw [if_pos zero] at last
    obtain ⟨z,bad⟩ := of_decide_eq_true last
    exact AffineCharacter.inconsistent s _ _ h z bad
  rw [if_neg zero] at last
  obtain ⟨sc,mem,budget,unit,rt,bad⟩ := of_decide_eq_true last
  have pm : c.base ∈ x.primeFactors := sx.symm ▸ mem
  have ep := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd pos.ne'
    (Nat.dvd_of_mem_primeFactors pm)
  have B := ExponentBudget.weighted (bits:=650918) pos (by decide : 0<1024) cap
  have ub : x.factorization c.base ≤ c.bound := by
    have single := Finset.single_le_sum (f:=fun b => Nat.log 2 (b^1024) * x.factorization b)
      (fun _ _ => Nat.zero_le _) pm
    by_contra! gt
    exact (Nat.not_lt_of_ge (budget.trans (Nat.mul_le_mul_left _ gt))) (single.trans_lt B)
  have iso := Nat.ModEq.sum (s:=s) (fun b hb => (unit b hb).mul_right (x.factorization b))
  have hh : Nat.ModEq (c.scale*c.modulus) (∑ b ∈ s, total c b * x.factorization b)
      (c.scale*x.factorization c.base) := by simpa [ite_mul,mem] using iso
  have he := Nat.ModEq.mul_left_cancel' sc.ne' (hh.symm.trans (h.trans rt))
  change x.factorization c.base % c.modulus = c.rhs % c.modulus at he
  rcases bad with gt|⟨z,lt⟩
  · rw [← he] at gt
    exact (Nat.not_lt_of_ge ((Nat.mod_le _ _).trans ub)) gt
  · rw [Nat.mod_eq_of_lt (ub.trans_lt lt),z] at he
    exact ep.ne' he

end Erdos889.DualLeaf
#print axioms Erdos889.DualLeaf.rejects
