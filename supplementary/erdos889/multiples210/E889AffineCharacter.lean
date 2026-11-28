import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Affine discrete-log constraints for a prescribed residue. The order can
be composite, in particular the full multiplicative-group order q-1. -/
namespace Erdos889.AffineCharacter

/-- A finite modular certificate gives the exact order even for composite m. -/
theorem order_verified {q z m : ℕ} (hm : 0 < m)
    (returns : (z : ZMod q)^m = 1)
    (shorter : ∀ r ∈ m.primeFactors, (z : ZMod q)^(m/r) ≠ 1) :
    orderOf (z : ZMod q) = m := by
  exact orderOf_eq_of_pow_and_pow_div_prime hm returns
    (fun r pr d => shorter r (pr.mem_primeFactors d hm.ne'))

/-- Knowing x modulo q gives an affine equation on its factor exponents
modulo the exact order of z. Only the bases of x need to be listed. -/
theorem row {x target q t z m rhs : ℕ} (S : Finset ℕ) (c : ℕ → ℕ)
    (hx : 0 < x) (sx : x.primeFactors ⊆ S) (res : Nat.ModEq q x target)
    (hm : 0 < m) (ord : orderOf (z : ZMod q) = m)
    (rhs_log : (target : ZMod q)^t = (z : ZMod q)^rhs)
    (logs : ∀ b ∈ S, (b : ZMod q)^t = (z : ZMod q)^(c b)) :
    (∑ b ∈ S, c b * x.factorization b) ≡ rhs [MOD m] := by
  have fac : (∏ b ∈ S, b ^ x.factorization b) = x := by
    calc
      _ = ∏ b ∈ x.primeFactors, b ^ x.factorization b := by
        symm
        apply Finset.prod_subset sx
        intro b _ h
        have hz : x.factorization b = 0 := Finsupp.notMem_support_iff.mp h
        rw [hz,pow_zero]
      _ = _ := Nat.prod_factorization_pow_eq_self hx.ne'
  have castFac : (∏ b ∈ S, (b : ZMod q) ^ x.factorization b) = (x : ZMod q) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod q) fac
  have finite : IsOfFinOrder (z : ZMod q) := orderOf_pos_iff.mp (ord.symm ▸ hm)
  rw [← ord, ← finite.pow_eq_pow_iff_modEq]
  calc
    _ = ∏ b ∈ S, (z : ZMod q) ^ (c b * x.factorization b) := (Finset.prod_pow_eq_pow_sum ..).symm
    _ = ∏ b ∈ S, ((b : ZMod q) ^ x.factorization b)^t := by
      apply Finset.prod_congr rfl
      intro b hb
      rw [pow_right_comm (b : ZMod q), logs b hb, pow_mul]
    _ = (x : ZMod q)^t := (Finset.prod_pow ..).trans (congrArg (·^t) castFac)
    _ = (target : ZMod q)^t := congrArg (·^t) ((ZMod.natCast_eq_natCast_iff ..).mpr res)
    _ = _ := rhs_log

#print axioms order_verified
#print axioms row
end Erdos889.AffineCharacter
