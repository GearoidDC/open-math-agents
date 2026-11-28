import E889Rank503Part0
import E889Rank503Part1
import E889Rank503Part2
import E889Rank503Part3

namespace Erdos889.Rank503
open RankSieve

/-- Every possible first offset at 503 forces an exponent above 81,364. -/
theorem certified {k : ℕ} (hk : 0<k) (hp : k<503) :
    ∃ cs : List Certificate, cs.all (valid 503 (insert 503 k.primeFactors)) = true ∧ 81364 < forced cs := by
  by_cases h1 : k < 127
  · exact Part0.certified (by omega) h1
  by_cases h127 : k < 253
  · exact Part1.certified (by omega) h127
  by_cases h253 : k < 379
  · exact Part2.certified (by omega) h253
  exact Part3.certified (by omega) hp

end Erdos889.Rank503

#print axioms Erdos889.Rank503.certified
