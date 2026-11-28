import E889RankReduction
import E889Rank503

/-! Application of the modular rank sieve to the prime 503. -/
namespace Erdos889.Rank503

/-- No larger solution can have 503 as its least missing prime. -/
theorem force {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<503 → q∣n) : 503∣n := by
  exact RankSieve.force_prime (p:=503) (u:=8) (bound:=81364) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) prior (fun _ hk hp => certified hk hp)

end Erdos889.Rank503
#print axioms Erdos889.Rank503.force
