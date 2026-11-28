import E889PackedTwelfth
import E889FastShard

/-! Six branched exclusions of offsets at the prime 37. -/
namespace Erdos889.PackedLate37
open PowerResidues ResidueBranches
set_option maxRecDepth 16000
set_option maxHeartbeats 0

namespace K30
private def p1 : Packet 4 := ⟨30,37,8222980095330,![2,3,5,37],![1,1,1,0],[(7,2),(13,4),(19,11),(31,30)],[(13,4),(17,13),(29,1),(41,30)]⟩
private theorem closes1 : EmptyClass 304250263527210 8222980095330 := by
  exact (p1).close37 (by decide +kernel) (by decide) (by decide) (by decide)
private def leaves211 : Array FastShard.Template := #[
  (⟨6,41,[(7,2),(19,1),(37,1),(43,1)],1,3,0,0⟩,[2,3,41]),
  (⟨30,37,[(7,2),(19,2),(31,1),(43,1)],1,3,0,0⟩,[2,3,5,37]),
  (⟨6,41,[(5,1),(43,1)],1,2,0,0⟩,[2,3,41]),
  (⟨30,37,[(13,1),(41,1),(43,1)],1,2,0,0⟩,[2,3,5,37])]
private def v211 : TreeVerifier.Node := ⟨43,#[-1,0,-1,-2,-3,-4,0,-4,-2,-4,-2,-2,-3,-4,-4,-4,-4,-4,-2,-4,-4,-4,-2,-3,-4,-2,-4,-2,-2,-4,0,-2,-4,-4,-2,-4,-2,-4,-4,-1,-2,-2,-4],#[0,0,0,0,0,0,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes211 : EmptyClass 304250263527210 802241960520 := by
  apply FastShard.node_sound PreparedTables.trusted leaves211 v211 (known := [])
  · simp
  · decide +kernel

private def leaves212 : Array FastShard.Template := #[
  (⟨24,41,[(7,2),(19,1),(37,1),(43,1)],1,3,0,0⟩,[2,3,41]),
  (⟨24,41,[(5,1),(43,1)],1,2,0,0⟩,[2,3,41]),
  (⟨30,37,[(7,2),(19,2),(31,1),(43,1)],1,3,0,0⟩,[2,3,5,37]),
  (⟨30,37,[(13,1),(41,1),(43,1)],1,2,0,0⟩,[2,3,5,37]),
  (⟨23,43,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[23,43])]
private def v212 : TreeVerifier.Node := ⟨43,#[-1,0,-2,-3,-2,-4,-4,-4,-3,-4,-3,-3,-2,-4,-4,-4,-4,-4,-3,-4,-4,-4,-3,-5,0,-3,-4,-3,-3,-4,0,-3,-4,-4,-3,-4,-3,-4,-4,-2,-3,-3,-4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes212 : EmptyClass 304250263527210 282790291083300 := by
  apply FastShard.node_sound PreparedTables.trusted leaves212 v212 (known := [])
  · simp
  · decide +kernel

private def leaves0 : Array FastShard.Template := #[
  (⟨2,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨3,41,[(17,2),(37,1)],1,4,0,0⟩,[3,41]),
  (⟨4,41,[(7,1),(19,2),(37,2)],1,3,0,0⟩,[2,41]),
  (⟨30,37,[(11,1),(13,1),(17,1),(41,1)],1,2,0,0⟩,[2,3,5,37]),
  (⟨8,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨11,41,[(17,2),(37,1)],1,4,0,0⟩,[11,41]),
  (⟨13,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[13,41]),
  (⟨15,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[3,5,41]),
  (⟨16,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨17,41,[(5,1),(13,2),(37,1)],1,4,0,0⟩,[17,41]),
  (⟨18,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨19,41,[(13,3),(17,1),(37,1)],1,4,0,0⟩,[19,41]),
  (⟨23,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[23,41]),
  (⟨27,41,[(17,2),(37,1)],1,4,0,0⟩,[3,41]),
  (⟨33,41,[(17,2),(37,1)],1,4,0,0⟩,[3,11,41]),
  (⟨36,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨37,41,[(3,1),(17,1)],1,2,0,0⟩,[41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-2,-3,-4,1,-4,-5,-4,-4,-6,-4,-7,-4,-8,-9,-10,-11,-12,-4,-4,-4,-13,1,-4,-4,-14,-4,-4,0,-4,-4,-15,-4,-4,-16,-17,-4,-4,-4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 802241960520 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [8222980095330,802241960520,282790291083300])
  · change ∀ T ∈ [8222980095330,802241960520,282790291083300], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, List.forall_mem_cons.mpr ⟨closes211, List.forall_mem_cons.mpr ⟨closes212, by simp⟩⟩⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 802241960520 := @closes0
end K30

namespace K31
private def p1 : Packet 2 := ⟨31,37,180905562097260,![31,37],![1,0],[(7,3),(13,5)],[(5,1),(13,5)]⟩
private theorem closes1 : EmptyClass 304250263527210 180905562097260 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p1).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=31) res big sol (by decide) (by decide +kernel) shape
private def leaves0 : Array FastShard.Template := #[
  (⟨31,37,[(5,4),(17,4),(41,1)],1,8,0,0⟩,[31,37]),
  (⟨6,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨8,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨27,41,[(17,2),(37,1)],1,4,0,0⟩,[3,41]),
  (⟨32,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-1,-1,-1,-2,-1,-3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-4,-1,-1,-1,0,-5,-1,-1,-1,-1,-1,-1,-1,-1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 2807846861820 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [180905562097260])
  · change ∀ T ∈ [180905562097260], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, by simp⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 2807846861820 := @closes0
end K31

namespace K32
private def p1 : Packet 2 := ⟨32,37,49337880571980,![2,37],![5,0],[(7,4),(19,13)],[(5,2),(17,15)]⟩
private theorem closes1 : EmptyClass 304250263527210 49337880571980 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p1).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=32) res big sol (by decide) (by decide +kernel) shape
private def leaves0 : Array FastShard.Template := #[
  (⟨32,37,[(5,2),(17,6),(41,1)],1,8,0,0⟩,[2,37]),
  (⟨32,37,[(11,4),(41,1)],1,5,0,0⟩,[2,37])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,0,-1,-1,-1,-1,-2,-1,-1,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 4813451763120 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [49337880571980])
  · change ∀ T ∈ [49337880571980], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, by simp⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 4813451763120 := @closes0
end K32

namespace K33
private def p1 : Packet 3 := ⟨33,37,222020462573910,![3,11,37],![1,1,0],[(7,5),(13,7),(19,14)],[(5,3),(13,7),(17,16)]⟩
private theorem closes1 : EmptyClass 304250263527210 222020462573910 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p1).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=33) res big sol (by decide) (by decide +kernel) shape
private def p145 : Packet 3 := ⟨33,37,207178986304290,![3,11,37],![1,1,0],[(7,5),(13,7),(19,14)],[(5,3),(13,7),(17,16)]⟩
private theorem closes145 : EmptyClass 304250263527210 207178986304290 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p145).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=33) res big sol (by decide) (by decide +kernel) shape
private def p152 : Packet 3 := ⟨33,37,229441200708720,![3,11,37],![1,1,0],[(7,5),(13,7),(19,14)],[(5,3),(13,7),(17,16)]⟩
private theorem closes152 : EmptyClass 304250263527210 229441200708720 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p152).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=33) res big sol (by decide) (by decide +kernel) shape
private def leaves0 : Array FastShard.Template := #[
  (⟨33,37,[(5,1),(13,1),(41,3)],1,4,0,0⟩,[3,11,37]),
  (⟨13,41,[(31,1),(37,2)],1,3,0,0⟩,[13,41]),
  (⟨24,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨25,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[5,41]),
  (⟨28,41,[(13,1),(17,3),(37,1)],1,4,0,0⟩,[2,7,41]),
  (⟨31,41,[(13,1),(37,1)],1,3,0,0⟩,[31,41]),
  (⟨38,41,[(5,2),(13,3),(17,1),(37,1)],1,4,0,0⟩,[2,19,41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-3,-4,-1,-1,-5,-1,-1,-6,-1,0,-1,1,-1,-1,-7,-1,-1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 6819056664420 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [222020462573910,207178986304290,229441200708720])
  · change ∀ T ∈ [222020462573910,207178986304290,229441200708720], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, List.forall_mem_cons.mpr ⟨closes145, List.forall_mem_cons.mpr ⟨closes152, by simp⟩⟩⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 6819056664420 := @closes0
end K33

namespace K35
private def p1 : Packet 3 := ⟨35,37,263135363050560,![5,7,37],![1,1,0],[(13,9),(19,16),(31,4)],[(13,9),(29,6),(41,35)]⟩
private theorem closes1 : EmptyClass 304250263527210 263135363050560 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p1).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=35) res big sol (by decide) (by decide +kernel) shape
private def p122 : Packet 3 := ⟨6,41,255714624915750,![2,3,41],![1,1,0],[(7,6),(13,6),(37,8)],[(5,1),(13,6),(29,6)]⟩
private theorem closes122 : EmptyClass 304250263527210 255714624915750 := by
  exact (p122).close37 (by decide +kernel) (by decide) (by decide) (by decide)
private def p125 : Packet 3 := ⟨35,37,240873148646130,![5,7,37],![1,1,0],[(13,9),(19,16),(31,4)],[(13,9),(29,6),(41,17)]⟩
private theorem closes125 : EmptyClass 304250263527210 240873148646130 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p125).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=35) res big sol (by decide) (by decide +kernel) shape
private def p126 : Packet 2 := ⟨29,41,277976839320180,![29,41],![1,0],[(13,3),(19,10)],[(13,3),(17,12)]⟩
private theorem closes126 : EmptyClass 304250263527210 277976839320180 := by
  exact (p126).close37 (by decide +kernel) (by decide) (by decide) (by decide)
private def leaves0 : Array FastShard.Template := #[
  (⟨35,37,[(3,1),(17,1),(29,1),(41,1)],1,2,0,0⟩,[5,7,37]),
  (⟨5,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[5,41]),
  (⟨7,41,[(13,1),(19,1),(37,2)],1,3,0,0⟩,[7,41]),
  (⟨8,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨9,41,[(17,2),(37,1)],1,4,0,0⟩,[3,41]),
  (⟨11,41,[(17,2),(37,1)],1,4,0,0⟩,[11,41]),
  (⟨13,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[13,41]),
  (⟨16,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨20,41,[(13,2),(17,1),(29,3),(37,1)],1,4,0,0⟩,[2,5,41]),
  (⟨21,41,[(5,2),(13,2),(37,1)],1,4,0,0⟩,[3,7,41]),
  (⟨22,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,11,41]),
  (⟨23,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[23,41]),
  (⟨24,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨28,41,[(19,2),(31,1),(37,1)],1,3,0,0⟩,[2,7,41]),
  (⟨32,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨38,41,[(5,2),(13,3),(17,1),(37,1)],1,4,0,0⟩,[2,19,41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-1,-1,-2,1,-3,-4,-5,-1,-6,-1,-7,-1,-1,-8,-1,1,-1,-9,-10,-11,-12,-13,-1,-1,-1,-14,1,-1,-1,-15,-1,-1,0,-1,-1,-16,-1,-1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 3409528332210 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [263135363050560,255714624915750,240873148646130,277976839320180])
  · change ∀ T ∈ [263135363050560,255714624915750,240873148646130,277976839320180], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, List.forall_mem_cons.mpr ⟨closes122, List.forall_mem_cons.mpr ⟨closes125, List.forall_mem_cons.mpr ⟨closes126, by simp⟩⟩⟩⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 3409528332210 := @closes0
end K35

namespace K36
private def p1 : Packet 3 := ⟨36,37,131567681525280,![2,3,37],![2,2,0],[(7,1),(13,10),(19,17)],[(5,1),(13,10),(17,2)]⟩
private theorem closes1 : EmptyClass 304250263527210 131567681525280 := by
  intro n big sol res
  obtain ⟨z,shape⟩ := (p1).shape (by decide +kernel) res sol
  exact TwelfthTree.gap (d:=36) res big sol (by decide) (by decide +kernel) shape
private def leaves0 : Array FastShard.Template := #[
  (⟨36,37,[(7,1),(41,1)],1,2,0,0⟩,[2,3,37]),
  (⟨3,41,[(7,3),(19,4),(37,1)],1,9,0,0⟩,[3,41]),
  (⟨4,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨36,37,[(5,1),(13,1),(41,3)],1,4,0,0⟩,[2,3,37]),
  (⟨15,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[3,5,41]),
  (⟨16,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨27,41,[(7,3),(19,4),(37,1)],1,9,0,0⟩,[3,41]),
  (⟨28,41,[(13,1),(17,3),(37,1)],1,4,0,0⟩,[2,7,41]),
  (⟨31,41,[(13,1),(37,1)],1,3,0,0⟩,[31,41]),
  (⟨34,41,[(5,1),(13,2),(37,1)],1,4,0,0⟩,[2,17,41]),
  (⟨38,41,[(5,2),(13,3),(17,1),(37,1)],1,4,0,0⟩,[2,19,41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-2,-3,-4,-1,-1,-1,-1,-1,-4,-1,-4,-1,-5,-6,-1,-4,-1,-4,-1,-1,-1,-1,-1,-4,-7,-8,-1,-1,-9,-4,-1,-10,-4,0,-4,-11,-1,-4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 5415133233510 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [131567681525280])
  · change ∀ T ∈ [131567681525280], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, by simp⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 5415133233510 := @closes0
end K36

end Erdos889.PackedLate37
#print axioms Erdos889.PackedLate37.K36.closed
