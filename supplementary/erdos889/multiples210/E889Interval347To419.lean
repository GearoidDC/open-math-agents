import E889Interval347To419Selection0
import E889Interval347To419Selection1

/-! Common weight vectors for all least missing primes from 347 through 419. -/
namespace Erdos889.IntervalRank.B347To419
open HomogeneousDual UniformRank
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem prime_list : ∀ i : Fin 73, (347+i.val).Prime → 347+i.val∈([347,349,353,359,367,373,379,383,389,397,401,409,419] : List ℕ) := by decide +kernel

theorem force {p n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prime : p.Prime) (low : 347≤p) (high : p≤419)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) : p∣n := by
  have m := prime_list ⟨p-347,by omega⟩
  simp only [show 347+(p-347)=p by omega] at m
  have mem := m prime
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact force347 big sol prior
  · exact force349 big sol prior
  · exact force353 big sol prior
  · exact force359 big sol prior
  · exact force367 big sol prior
  · exact force373 big sol prior
  · exact force379 big sol prior
  · exact force383 big sol prior
  · exact force389 big sol prior
  · exact force397 big sol prior
  · exact force401 big sol prior
  · exact force409 big sol prior
  · exact force419 big sol prior

end Erdos889.IntervalRank.B347To419
#print axioms Erdos889.IntervalRank.B347To419.force
