import E889UniformBand
import E889PreparedTables

/-! Common weight vectors for all least missing primes from 347 through 419. -/
namespace Erdos889.IntervalRank.B347To419
open HomogeneousDual UniformRank
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def s64 : List ℕ := [389]
def pool64 : Pool := ⟨389,s64,#[
  ⟨s64,[(47,333925),(101,323380),(139,263625),(149,273125),(151,194028),(191,340400),(223,294975)],404225⟩]⟩
theorem structural64 : poolOK PreparedTables.book 347 81364 pool64=true := by decide +kernel

private def s65 : List ℕ := [397]
def pool65 : Pool := ⟨397,s65,#[
  ⟨s65,[(47,187775),(59,255300),(101,172753),(139,590150),(149,333500),(151,148074),(223,333500),(233,340400)],616975⟩]⟩
theorem structural65 : poolOK PreparedTables.book 347 81364 pool65=true := by decide +kernel

private def s66 : List ℕ := [401]
def pool66 : Pool := ⟨401,s66,#[
  ⟨s66,[(59,349650),(101,202797),(109,590150),(149,137025),(151,202797),(163,456025),(223,78300),(233,524475)],724275⟩]⟩
theorem structural66 : poolOK PreparedTables.book 347 81364 pool66=true := by decide +kernel

private def s67 : List ℕ := [409]
def pool67 : Pool := ⟨409,s67,#[
  ⟨s67,[(59,479520),(97,405594),(149,175392),(163,480704),(193,840159),(223,676512),(233,351648),(271,240352)],927072⟩]⟩
theorem structural67 : poolOK PreparedTables.book 347 81364 pool67=true := by decide +kernel

end Erdos889.IntervalRank.B347To419
#print axioms Erdos889.IntervalRank.B347To419.structural64
