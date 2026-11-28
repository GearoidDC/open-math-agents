import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-! Integer lower weights for exhaustive enumeration of exponent tuples. -/
namespace Erdos889.ExponentBudget
open Finset

/-- Rounding every scaled logarithm down retains every factorization below
the binary cutoff. The replay uses scale 1024 and bits 650918. -/
theorem weighted {x scale bits : ℕ} (pos : 0<x) (sc : 0<scale) (cap : x<2^bits) :
    (∑ b ∈ x.primeFactors, Nat.log 2 (b^scale) * x.factorization b) < bits*scale := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  calc
    _ = ∏ b ∈ x.primeFactors, 2^(Nat.log 2 (b^scale) * x.factorization b) :=
      (prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ b ∈ x.primeFactors, (b^x.factorization b)^scale := by
      apply prod_le_prod'
      intro b hb
      rw [pow_mul,pow_right_comm b]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2
        (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hb).ne_zero)) _
    _ = x^scale := by
      rw [Finset.prod_pow]
      exact congrArg (·^scale) (show (∏ b ∈ x.primeFactors, b^x.factorization b) = x from
        Nat.prod_factorization_pow_eq_self pos.ne')
    _ < (2^bits)^scale := Nat.pow_lt_pow_left cap sc.ne'
    _ = _ := (pow_mul ..).symm

end Erdos889.ExponentBudget
#print axioms Erdos889.ExponentBudget.weighted
