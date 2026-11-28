import E889TwelfthResidue

/-! Reconstruct an integer times a power from congruences on all valuations. -/
namespace Erdos889.PowerResidues
open Finset

theorem reconstruct {x d m : ℕ} (xp : x≠0) (dp : d≠0)
    (inc : d.primeFactors ⊆ x.primeFactors)
    (exps : ∀ b ∈ x.primeFactors, x.factorization b % m = d.factorization b) :
    ∃ z : ℕ, x=d*z^m := by
  let z := ∏ b ∈ x.primeFactors, b^(x.factorization b / m)
  refine ⟨z,?_⟩
  have dx : (∏ b ∈ x.primeFactors, b^d.factorization b)=d := by
    have product := Nat.prod_factorization_pow_eq_self dp
    change (∏ b ∈ d.primeFactors, b^d.factorization b)=d at product
    refine Eq.trans ?_ product
    symm
    apply Finset.prod_subset inc
    intro b _ absent
    have zero : d.factorization b=0 := Finsupp.notMem_support_iff.mp absent
    simp [zero]
  have product := Nat.prod_factorization_pow_eq_self xp
  change (∏ b ∈ x.primeFactors, b^x.factorization b)=x at product
  calc
    x = _ := product.symm
    _ = ∏ b ∈ x.primeFactors, b^d.factorization b*(b^(x.factorization b/m))^m := by
      apply Finset.prod_congr rfl
      intro b hb
      rw [Fourteen.group b (x.factorization b) m,exps b hb]
    _ = d*z^m := by rw [Finset.prod_mul_distrib,dx,Finset.prod_pow]

end Erdos889.PowerResidues
#print axioms Erdos889.PowerResidues.reconstruct
