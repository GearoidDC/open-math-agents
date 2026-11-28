import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Character rows for factored integers that are equal modulo q. -/
namespace Erdos889.CharacterRow

private theorem character_power {x q t z : ℕ} (S : Finset ℕ) (c : ℕ → ℕ)
    (hx : 0 < x) (sx : x.primeFactors ⊆ S)
    (logs : ∀ b ∈ S, (b : ZMod q)^t = (z : ZMod q)^(c b)) :
    (x : ZMod q)^t = (z : ZMod q)^(∑ b ∈ S, c b * x.factorization b) := by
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
  calc
    _ = (∏ b ∈ S, (b : ZMod q) ^ x.factorization b)^t := congrArg (·^t) castFac.symm
    _ = ∏ b ∈ S, ((b : ZMod q)^x.factorization b)^t := (Finset.prod_pow ..).symm
    _ = ∏ b ∈ S, (z : ZMod q)^(c b * x.factorization b) := by
      apply Finset.prod_congr rfl
      intro b hb
      rw [pow_right_comm, logs b hb, pow_mul]
    _ = _ := Finset.prod_pow_eq_pow_sum ..

/-- Comparing a finite-order character on x and k gives a linear congruence
between the exponents in their prime factorizations. -/
theorem balance {x k q t z ell : ℕ} (S : Finset ℕ) (c : ℕ → ℕ)
    (hx : 0 < x) (hk : 0 < k) (sx : x.primeFactors ⊆ S) (sk : k.primeFactors ⊆ S)
    (modEq : Nat.ModEq q x k) (prime : ell.Prime) (returns : (z : ZMod q)^ell = 1)
    (nontriv : (z : ZMod q) ≠ 1)
    (logs : ∀ b ∈ S, (b : ZMod q)^t = (z : ZMod q)^(c b)) :
    (∑ b ∈ S, c b * x.factorization b) ≡ (∑ b ∈ S, c b * k.factorization b) [MOD ell] := by
  let : Fact ell.Prime := ⟨prime⟩
  have fin : IsOfFinOrder (z : ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr ⟨ell,prime.pos,returns⟩
  rw [← orderOf_eq_prime returns nontriv, ← fin.pow_eq_pow_iff_modEq]
  rw [← character_power S c hx sx logs, ← character_power S c hk sk logs]
  exact congrArg (·^t) ((ZMod.natCast_eq_natCast_iff ..).mpr modEq)

#print axioms balance
end Erdos889.CharacterRow
