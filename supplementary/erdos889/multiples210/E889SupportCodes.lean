import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Erdos889.SupportCodes

/-- Products with one exponent between zero and `E` for each member of `s`. -/
noncomputable def products (s : Finset ℕ) (E : ℕ) : Finset ℕ :=
  Finset.univ.image fun e : s → Fin (E + 1) => ∏ p : s, p.val ^ (e p).val

theorem card_products_le (s : Finset ℕ) (E : ℕ) :
    (products s E).card ≤ (E + 1) ^ s.card := by
  classical
  unfold products
  exact Finset.card_image_le.trans (by simp)

theorem mem_products {x E : ℕ} (s : Finset ℕ) (hx : 0 < x)
    (supp : x.primeFactors ⊆ s) (cap : x < 2 ^ (E + 1)) : x ∈ products s E := by
  classical
  have bound (p : ℕ) : x.factorization p < E + 1 := by
    by_cases hp : p.Prime
    · by_contra! he
      exact (Nat.not_le_of_gt cap) <| calc
        2 ^ (E + 1) ≤ 2 ^ x.factorization p := Nat.pow_le_pow_right (by decide) he
        _ ≤ p ^ x.factorization p := Nat.pow_le_pow_left hp.two_le _
        _ ≤ x := Nat.le_of_dvd hx (Nat.ordProj_dvd x p)
    · simp [Nat.factorization_eq_zero_of_not_prime x hp]
  let code (p : s) : Fin (E + 1) := ⟨x.factorization p.val, bound p.val⟩
  refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩
  change (∏ p : s, p.val ^ x.factorization p.val) = x
  calc
    _ = ∏ p ∈ s, p ^ x.factorization p := Finset.prod_attach s _
    _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
      symm
      apply Finset.prod_subset supp
      intro p _ hp
      have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
    _ = x := Nat.prod_factorization_pow_eq_self hx.ne'

#print axioms card_products_le
#print axioms mem_products

end Erdos889.SupportCodes
