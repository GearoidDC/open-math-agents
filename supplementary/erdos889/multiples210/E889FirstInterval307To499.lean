import E889Conditional307
import E889Conditional311
import E889Conditional313
import E889Composite317
import E889Conditional331
import E889Conditional337
import E889Interval347To419
import E889Composite421
import E889Interval431To443
import E889Interval449To499

/-! Collect the first-hit exponent exclusions for the 33 consecutive primes
between 307 and 499. -/
namespace Erdos889.FirstInterval307To499

private theorem classes : ∀ i : Fin 193, (307+i.val).Prime →
    (307+i.val)∈([307,311,313,317,331,337,421] : List ℕ) ∨
      (347≤307+i.val ∧ 307+i.val≤419) ∨ (431≤307+i.val ∧ 307+i.val≤443) ∨
      449≤307+i.val := by decide +kernel

theorem force {p n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prime : p.Prime) (low : 307≤p) (high : p≤499)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) : p∣n := by
  have branch := classes ⟨p-307,by omega⟩
  simp only [show 307+(p-307)=p by omega] at branch
  rcases branch prime with small|⟨lo,hi⟩|⟨lo,hi⟩|lo
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ConditionalFirst.P307.force big sol prior
    · exact ConditionalFirst.P311.force big sol prior
    · exact ConditionalFirst.P313.force big sol prior
    · exact CompositeRank.P317.force big sol prior
    · exact ConditionalFirst.P331.force big sol prior
    · exact ConditionalFirst.P337.force big sol prior
    · exact CompositeRank.P421.force big sol prior
  · exact IntervalRank.B347To419.force big sol prime lo hi prior
  · exact IntervalRank.B431To443.force big sol prime lo hi prior
  · exact IntervalRank.B449To499.force big sol prime lo high prior

end Erdos889.FirstInterval307To499
#print axioms Erdos889.FirstInterval307To499.force
