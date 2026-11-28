import E889Interval347To419Pools0
import E889Interval347To419Pools1
import E889Interval347To419Pools2
import E889Interval347To419Pools3
import E889Interval347To419Pools4

/-! Common weight vectors for all least missing primes from 347 through 419. -/
namespace Erdos889.IntervalRank.B347To419
open HomogeneousDual UniformRank
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def pools : Array Pool := #[pool0,pool1,pool2,pool3,pool4,pool5,pool6,pool7,pool8,pool9,pool10,pool11,pool12,pool13,pool14,pool15,pool16,pool17,pool18,pool19,pool20,pool21,pool22,pool23,pool24,pool25,pool26,pool27,pool28,pool29,pool30,pool31,pool32,pool33,pool34,pool35,pool36,pool37,pool38,pool39,pool40,pool41,pool42,pool43,pool44,pool45,pool46,pool47,pool48,pool49,pool50,pool51,pool52,pool53,pool54,pool55,pool56,pool57,pool58,pool59,pool60,pool61,pool62,pool63,pool64,pool65,pool66,pool67]
def indices : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,3,0,4,0,0,1,5,0,0,2,0,0,6,0,6,0,1,3,0,0,4,4,2,0,7,0,8,1,0,5,9,0,0,0,3,2,10,0,1,0,4,6,28,0,22,6,0,0,2,1,12,3,5,0,5,0,9,4,0,4,19,2,28,0,0,7,8,0,13,8,6,1,29,0,20,5,6,9,14,0,24,0,1,0,14,3,30,2,0,10,30,0,31,1,4,0,7,4,15,6,2,28,3,0,1,22,7,6,0,0,23,0,8,2,31,1,19,12,0,3,32,5,32,0,9,5,22,0,16,9,0,4,13,0,33,4,3,19,17,2,33,28,10,0,21,0,34,7,1,8,18,0,2,13,4,8,8,6,0,1,37,29,34,0,35,20,37,5,18,6,23,9,0,14,21,0,35,29,2,0,36,1,36,0,12,14,16,3,17,30,5,2,19,0,41,10,5,30,35,0,46,31,9,1,51,4,48,0,0,7,30,4,50,15,26,6,53,2,42,28,38,3,7,0,54,1,0,22,0,7,51,6,8,0,44,0,49,23,24,0,53,8,46,2,6,31,45,1,42,19,38,12,32,0,28,3,20,32,1,5,54,32,6,0,54,9,48,5,14,22,46,0,3,16,24,9,55,0,43,4,1,13,52,0,47,33,14,4,43,3,39,19,37,17,55,2,55,33,0,28,56,10,49,0,39,21,51,0,2,34,39,7,47,1,56,8,4,18,44,0,54,2,7,13,50,4,0,8,25,8,27,6,57,0,2,1,58,11,44,29,3,34,59,0,4,35,1,20,45,11,60,5,7,18,48,6,61,23,0,9,52,0,62,14,27,21,63,0,26,35,8,29,64,2,53,0,40,36,45,1,65,36,27,0,66,12,51,14,0,16,50,3,67,17,40,30,47,5,43,2,41,19]
theorem checked : ∀ g∈pools, poolOK PreparedTables.book 347 81364 g=true := by
  intro g h
  simp [pools] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact structural0
  · exact structural1
  · exact structural2
  · exact structural3
  · exact structural4
  · exact structural5
  · exact structural6
  · exact structural7
  · exact structural8
  · exact structural9
  · exact structural10
  · exact structural11
  · exact structural12
  · exact structural13
  · exact structural14
  · exact structural15
  · exact structural16
  · exact structural17
  · exact structural18
  · exact structural19
  · exact structural20
  · exact structural21
  · exact structural22
  · exact structural23
  · exact structural24
  · exact structural25
  · exact structural26
  · exact structural27
  · exact structural28
  · exact structural29
  · exact structural30
  · exact structural31
  · exact structural32
  · exact structural33
  · exact structural34
  · exact structural35
  · exact structural36
  · exact structural37
  · exact structural38
  · exact structural39
  · exact structural40
  · exact structural41
  · exact structural42
  · exact structural43
  · exact structural44
  · exact structural45
  · exact structural46
  · exact structural47
  · exact structural48
  · exact structural49
  · exact structural50
  · exact structural51
  · exact structural52
  · exact structural53
  · exact structural54
  · exact structural55
  · exact structural56
  · exact structural57
  · exact structural58
  · exact structural59
  · exact structural60
  · exact structural61
  · exact structural62
  · exact structural63
  · exact structural64
  · exact structural65
  · exact structural66
  · exact structural67
theorem supports : offsetOK 419 pools indices=true := by decide +kernel

end Erdos889.IntervalRank.B347To419
#print axioms Erdos889.IntervalRank.B347To419.supports
