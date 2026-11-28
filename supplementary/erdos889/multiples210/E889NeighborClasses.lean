import E889NeighborSquare
import E889ResidueBranches

/-! The three neighboring-factor obstructions as residue-class exclusions. -/
namespace Erdos889.NeighborSquare
open ResidueBranches

theorem empty_class {k R : ℕ} (hk : k∈([12,18,24] : List ℕ)) (hit : 31∣R+k) :
    EmptyClass 200560490130 R := by
  intro n big sol res
  apply exclude hk big sol
  exact Nat.modEq_zero_iff_dvd.mp (((res.of_dvd (by decide : 31∣200560490130)).add_right k).trans
    (Nat.modEq_zero_iff_dvd.mpr hit))

theorem closes12 : EmptyClass 200560490130 6469693230 :=
  empty_class (k:=12) (by decide) (by decide)

theorem closes18 : EmptyClass 200560490130 109984784910 :=
  empty_class (k:=18) (by decide) (by decide)

theorem closes24 : EmptyClass 200560490130 12939386460 :=
  empty_class (k:=24) (by decide) (by decide)

end Erdos889.NeighborSquare
#print axioms Erdos889.NeighborSquare.closes12
#print axioms Erdos889.NeighborSquare.closes18
#print axioms Erdos889.NeighborSquare.closes24
