import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A power saving for the least odd prime giving even order

Source: https://mathoverflow.net/questions/403147/
Credit: @GearoidDC

Rao asks for an improvement over the edited Burgess exponent for primes q.
We interpret this as a fixed exponent strictly below 1/(4√e), with a uniform
implied constant for all sufficiently large prime q. A bounded witness is
equivalent to the same upper bound for the least qualifying odd prime.
-/

namespace OMA.S_mo_403147

theorem main :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / (4 * Real.sqrt (Real.exp 1)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.Prime →
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≠ q ∧ Even (orderOf (q : ZMod p)) ∧
          (p : ℝ) ≤ C * (q : ℝ) ^ θ := by
  sorry

end OMA.S_mo_403147
