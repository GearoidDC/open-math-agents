import E889Prime503Closure
import E889RankGroups
import E889SecondMissing
import E889SophieFactors
import E889ExponentBudget
import E889AffineCombination

/-! Global applications and structural lemmas for the modular family sieve. -/
namespace Erdos889.RankProgress

/-- The full 503 case is excluded and only ten first offsets can remain for 31. -/
theorem restrictions {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) :
    ((∀ q : ℕ, q.Prime → q<503 → q∣n) → 503∣n) ∧
    (∀ k : ℕ, 0<k → k<31 → 31∣n+k → k ∈ [11,12,14,18,21,22,24,26,28,30]) := by
  exact ⟨Rank503.force big sol, fun _ pos lt hit => SophieFactors.remaining_thirty_one big sol pos lt hit⟩

end Erdos889.RankProgress
#print axioms Erdos889.RankProgress.restrictions
#print axioms Erdos889.SecondMissing.support
#print axioms Erdos889.AffineCharacter.beyond_cap
