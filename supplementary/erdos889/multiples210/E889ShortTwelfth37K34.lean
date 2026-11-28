import E889TwelfthResidue
import E889ThirtyFourAt37
import E889FastShard

/-! Exhaustive short tree for a missing 37. -/
namespace Erdos889.ShortTwelfth.P37K34
open ResidueBranches TwelfthTree
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem closes4 : EmptyClass 32589158477190044730 11450244870364069770 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=37) (d:=34) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({2,17,37} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+34).factorization 2
  let a1 := (n+34).factorization 17
  let a2 := (n+34).factorization 37
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+34≠0)
  change (∏ b ∈ (n+34).primeFactors, b^(n+34).factorization b)=n+34 at product
  rw [sup] at product
  have fac : n+34=2^a0*17^a1*37^a2*1^0 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,a2,mul_assoc])
  have tab3 : ∀ v0 v1 v2 : Fin 3, test 3 2 17 37 1 v0 v1 v2 0 [(7,6),(19,15),(43,34)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1,h3_2⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩ ⟨a2%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,6),(19,15),(43,34)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1 h3_2
  have tab4 : ∀ v0 v1 v2 : Fin 4, test 4 2 17 37 1 v0 v1 v2 0 [(5,4),(13,8),(53,34)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1,h4_2⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩ ⟨a2%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(5,4),(13,8),(53,34)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1 h4_2
  have g0 : a0%12=1 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=1 := merge_residue (by decide) h3_1 h4_1
  have g2 : a2%12=0 := merge_residue (by decide) h3_2 h4_2
  have hit : 37∣n+34 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 37 ∣ 32589158477190044730)).add_right 34).trans (Nat.modEq_zero_iff_dvd.mpr (by decide : 37 ∣ 11450244870364069770+34)))
  let u := 2^(a0/12)*17^(a1/12)*37^(a2/12)
  apply ThirtyFourAt37.obstruct (z:=u) big sol hit
  rw [fac,Fourteen.group 2 a0 12,Fourteen.group 17 a1 12,Fourteen.group 37 a2 12,g0,g1,g2]
  dsimp only [u]
  ring

private def leaves74 : Array FastShard.Template := #[
  (⟨42,53,[(19,1),(37,1),(61,1)],1,3,0,0⟩,[2,3,7,53]),
  (⟨34,37,[(5,1),(53,2),(61,1)],1,4,0,0⟩,[2,17,37]),
  (⟨34,37,[(19,2),(31,1),(43,2),(61,1)],1,3,0,0⟩,[2,17,37]),
  (⟨34,37,[(11,1),(31,4),(41,2),(61,1)],1,5,0,0⟩,[2,17,37])]
private def v74 : TreeVerifier.Node := ⟨61,#[-1,0,-2,-2,-2,-2,-2,-2,-2,-3,-2,-2,-3,-2,-4,-2,-2,-2,-3,-3,-2,-3,-3,-2,-2,-4,-2,-2,-2,-2,-2,-2,-2,-4,0,-2,-2,-4,-3,-3,-2,-2,0,-2,-2,-2,-2,-2,-3,-2,-2,-2,-2,-3,-2,-2,-2,-2,-2,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes74 : EmptyClass 1922760350154212639070 1882559853287143430400 := by
  apply FastShard.node_sound PreparedTables.trusted leaves74 v74 (known := [])
  · simp
  · decide +kernel

private def leaves73 : Array FastShard.Template := #[
  (⟨2,59,[(17,1),(37,2)],1,8,0,0⟩,[2,59]),
  (⟨3,59,[(13,3),(17,2),(37,1)],1,4,0,0⟩,[3,59]),
  (⟨4,59,[(17,1),(37,2)],1,8,0,0⟩,[2,59]),
  (⟨34,37,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,17,37]),
  (⟨10,59,[(13,3),(17,2),(37,1)],1,4,0,0⟩,[2,5,59]),
  (⟨11,59,[(13,1),(17,1),(37,1)],1,4,0,0⟩,[11,59]),
  (⟨42,53,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,3,7,53]),
  (⟨24,59,[(5,2),(17,3),(37,2),(41,5)],1,8,0,0⟩,[2,3,59]),
  (⟨28,59,[(13,1),(17,3),(37,1)],1,4,0,0⟩,[2,7,59]),
  (⟨32,59,[(17,1),(37,2)],1,8,0,0⟩,[2,59]),
  (⟨43,59,[(17,5),(37,2)],1,8,0,0⟩,[43,59]),
  (⟨46,59,[(5,3),(53,1)],1,4,0,0⟩,[2,23,59]),
  (⟨49,59,[(3,1),(37,1)],1,2,0,0⟩,[7,59]),
  (⟨51,59,[(13,3),(37,3),(41,3),(53,1)],1,4,0,0⟩,[3,17,59]),
  (⟨54,59,[(5,2),(17,3),(37,2),(41,5)],1,8,0,0⟩,[2,3,59])]
private def v73 : TreeVerifier.Node := ⟨59,#[1,0,-1,-2,-3,-4,-4,-4,-4,-4,-5,-6,-4,-4,-4,-4,-7,-4,-4,-4,-7,-7,-4,-7,-8,-4,-7,-4,-9,-4,-4,-4,-10,-4,0,-7,-4,-7,-7,-7,-4,-7,0,-11,-4,-4,-12,-4,-4,-13,-7,-14,-4,-7,-15,-7,-7,-4,-4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes73 : EmptyClass 32589158477190044730 24977820087310880790 := by
  apply FastShard.node_sound PreparedTables.trusted leaves73 v73 (known := [1882559853287143430400])
  · change ∀ T ∈ [1882559853287143430400], EmptyClass 1922760350154212639070 T
    exact List.forall_mem_cons.mpr ⟨closes74, by simp⟩
  · decide +kernel

private def leaves79 : Array FastShard.Template := #[
  (⟨34,37,[(5,4),(41,5),(53,2),(73,7)],1,8,0,0⟩,[2,17,37]),
  (⟨34,37,[(3,2),(41,1),(73,1)],1,4,0,0⟩,[2,17,37]),
  (⟨34,37,[(7,1),(19,2),(73,1)],1,3,0,0⟩,[2,17,37]),
  (⟨46,53,[(5,2),(41,7),(73,1)],1,8,0,0⟩,[2,23,53])]
private def v79 : TreeVerifier.Node := ⟨73,#[-1,0,-2,-2,-2,-2,-3,-2,-2,-2,-2,-2,-2,-2,-4,-2,-2,-1,-2,-2,-4,-2,-2,-2,-3,-2,-2,-3,-2,-3,-2,-2,-2,-2,0,-2,-2,-2,-2,-1,-2,-1,-2,-2,-1,-2,0,-2,-1,-2,-2,-3,-2,-2,-1,-2,-2,-2,-2,-2,-2,-2,-1,-2,-2,-2,-2,-3,-4,-2,-2,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes79 : EmptyClass 557940830126698960967415390 135430818531518972677455240 := by
  apply FastShard.node_sound PreparedTables.trusted leaves79 v79 (known := [])
  · simp
  · decide +kernel

private def leaves78 : Array FastShard.Template := #[
  (⟨34,37,[(41,1),(71,1)],1,2,0,0⟩,[2,17,37]),
  (⟨34,37,[(11,4),(31,1),(41,1),(71,1)],1,5,0,0⟩,[2,17,37]),
  (⟨46,53,[(17,1),(41,1),(71,1)],1,2,0,0⟩,[2,23,53]),
  (⟨46,53,[(11,2),(31,2),(41,1),(71,4)],1,5,0,0⟩,[2,23,53]),
  (⟨35,71,[(3,1),(53,1)],1,2,0,0⟩,[5,7,71])]
private def v78 : TreeVerifier.Node := ⟨71,#[1,0,-1,-2,-1,-1,-2,-1,-3,-1,-1,-4,-2,-2,-1,-1,-1,-2,-1,-1,-2,-2,-1,-2,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,0,-5,-2,-2,-2,-2,-2,-1,-2,-2,-2,-1,0,-1,-1,-2,-2,-1,-2,-2,-4,-1,-1,-1,-2,-2,-1,-2,-1,-2,-4,-1,-4,-1,-1,-1,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes78 : EmptyClass 7858321551080267055879090 1839352163154432727510710 := by
  apply FastShard.node_sound PreparedTables.trusted leaves78 v78 (known := [135430818531518972677455240])
  · change ∀ T ∈ [135430818531518972677455240], EmptyClass 557940830126698960967415390 T
    exact List.forall_mem_cons.mpr ⟨closes79, by simp⟩
  · decide +kernel

private def leaves77 : Array FastShard.Template := #[
  (⟨46,53,[(19,1),(37,1),(67,1)],1,3,0,0⟩,[2,23,53]),
  (⟨34,37,[(19,2),(31,1),(43,1),(67,1)],1,3,0,0⟩,[2,17,37]),
  (⟨34,37,[(53,1),(67,1)],1,2,0,0⟩,[2,17,37]),
  (⟨14,67,[(5,1),(37,1),(41,1)],1,4,0,0⟩,[2,7,67]),
  (⟨46,53,[(5,1),(17,1),(67,1)],1,2,0,0⟩,[2,23,53])]
private def v77 : TreeVerifier.Node := ⟨67,#[1,0,-1,-1,-2,-3,-2,-2,-3,-3,-3,-3,-3,-3,-4,-3,-2,-3,-3,-3,-3,-2,-5,-5,-3,-3,-2,-5,-3,-2,-3,-2,-2,-3,0,-2,-3,-3,-1,-3,-2,-3,-3,-2,-2,-3,0,-3,-2,-2,-2,-2,-3,-2,-3,-1,-2,-2,-2,-2,-1,-3,-3,-1,-3,-3,-3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes77 : EmptyClass 117288381359406970983270 80026442763328162761660 := by
  apply FastShard.node_sound PreparedTables.trusted leaves77 v77 (known := [1839352163154432727510710])
  · change ∀ T ∈ [1839352163154432727510710], EmptyClass 7858321551080267055879090 T
    exact List.forall_mem_cons.mpr ⟨closes78, by simp⟩
  · decide +kernel

private def leaves76 : Array FastShard.Template := #[
  (⟨34,37,[(5,1),(53,2),(61,1)],1,4,0,0⟩,[2,17,37]),
  (⟨34,37,[(19,2),(31,1),(43,2),(61,1)],1,3,0,0⟩,[2,17,37]),
  (⟨34,37,[(11,1),(31,4),(41,2),(61,1)],1,5,0,0⟩,[2,17,37])]
private def v76 : TreeVerifier.Node := ⟨61,#[1,0,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-2,-1,-3,-1,-1,-1,-2,-2,-1,-2,-2,-1,-1,-3,-1,-1,-1,-1,-1,-1,-1,-3,0,-1,-1,-3,-2,-2,-1,-1,-1,-1,-1,-1,0,-1,-2,-1,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes76 : EmptyClass 1922760350154212639070 1193268407005444559790 := by
  apply FastShard.node_sound PreparedTables.trusted leaves76 v76 (known := [80026442763328162761660])
  · change ∀ T ∈ [80026442763328162761660], EmptyClass 117288381359406970983270 T
    exact List.forall_mem_cons.mpr ⟨closes77, by simp⟩
  · decide +kernel

private def leaves75 : Array FastShard.Template := #[
  (⟨46,53,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,23,53]),
  (⟨34,37,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,17,37]),
  (⟨10,59,[(13,3),(17,2),(37,1)],1,4,0,0⟩,[2,5,59]),
  (⟨11,59,[(13,1),(17,1),(37,1)],1,4,0,0⟩,[11,59]),
  (⟨20,59,[(13,3),(17,2),(37,1)],1,4,0,0⟩,[2,5,59]),
  (⟨21,59,[(13,1),(17,3),(29,3),(37,1)],1,4,0,0⟩,[3,7,59]),
  (⟨24,59,[(5,2),(17,3),(37,2),(41,5)],1,8,0,0⟩,[2,3,59]),
  (⟨26,59,[(17,1),(29,4),(37,2),(41,2)],1,8,0,0⟩,[2,13,59]),
  (⟨37,59,[(3,2),(17,3)],1,4,0,0⟩,[59]),
  (⟨39,59,[(17,3),(53,1)],1,4,0,0⟩,[3,13,59]),
  (⟨41,59,[(13,1),(17,3),(37,1)],1,4,0,0⟩,[41,59]),
  (⟨43,59,[(17,5),(37,2)],1,8,0,0⟩,[43,59]),
  (⟨54,59,[(5,2),(17,3),(37,2),(41,5)],1,8,0,0⟩,[2,3,59]),
  (⟨56,59,[(5,3),(13,2),(17,3),(53,1)],1,4,0,0⟩,[2,7,59])]
private def v75 : TreeVerifier.Node := ⟨59,#[1,0,-1,-1,-1,-2,-2,-2,-2,-2,-3,-4,-2,-2,-2,-2,-1,-2,-2,-2,-5,-6,-2,-1,-7,-2,-8,-2,-1,-2,-2,-2,-1,-2,0,-1,-2,-9,-1,-10,-2,-11,-2,-12,-2,-2,0,-2,-2,-1,-1,-1,-2,-1,-13,-1,-14,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes75 : EmptyClass 32589158477190044730 20058701826602949510 := by
  apply FastShard.node_sound PreparedTables.trusted leaves75 v75 (known := [1193268407005444559790])
  · change ∀ T ∈ [1193268407005444559790], EmptyClass 1922760350154212639070 T
    exact List.forall_mem_cons.mpr ⟨closes76, by simp⟩
  · decide +kernel

private def leaves3 : Array FastShard.Template := #[
  (⟨2,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨3,53,[(17,2),(37,1)],1,4,0,0⟩,[3,53]),
  (⟨4,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨34,37,[(3,1),(41,1),(53,1)],1,2,0,0⟩,[2,17,37]),
  (⟨7,53,[(13,1),(19,2),(37,2)],1,3,0,0⟩,[7,53]),
  (⟨8,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨11,53,[(17,2),(37,1)],1,4,0,0⟩,[11,53]),
  (⟨12,53,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,53]),
  (⟨13,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[13,53]),
  (⟨14,53,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,7,53]),
  (⟨15,53,[(19,7),(37,1)],1,9,0,0⟩,[3,5,53]),
  (⟨16,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨20,53,[(13,3),(17,2),(37,1)],1,4,0,0⟩,[2,5,53]),
  (⟨22,53,[(5,3),(17,3),(37,1),(41,3)],1,4,0,0⟩,[2,11,53]),
  (⟨26,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,13,53]),
  (⟨29,53,[(7,1),(37,2)],1,3,0,0⟩,[29,53]),
  (⟨31,53,[(17,3),(37,1),(41,2)],1,4,0,0⟩,[31,53]),
  (⟨32,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨36,53,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,53]),
  (⟨37,53,[(3,2),(17,1)],1,4,0,0⟩,[53]),
  (⟨39,53,[(7,1),(19,2),(37,2),(43,2)],1,3,0,0⟩,[3,13,53]),
  (⟨48,53,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,53]),
  (⟨52,53,[(7,1),(31,2),(37,1)],1,3,0,0⟩,[2,13,53])]
private def v3 : TreeVerifier.Node := ⟨53,#[1,0,-1,-2,-3,-4,-4,-5,-6,-4,-4,-7,-8,-9,-10,-11,-12,-4,-4,-4,-13,-4,-14,-4,-4,-4,-15,-4,-4,-16,-4,-17,-18,-4,0,-4,-19,-20,-4,-21,-4,-4,1,-4,-4,-4,1,-4,-22,-4,-4,-4,-23],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes3 : EmptyClass 614889782588491410 382228783771224390 := by
  apply FastShard.node_sound PreparedTables.trusted leaves3 v3 (known := [11450244870364069770,24977820087310880790,20058701826602949510])
  · change ∀ T ∈ [11450244870364069770,24977820087310880790,20058701826602949510], EmptyClass 32589158477190044730 T
    exact List.forall_mem_cons.mpr ⟨closes4, List.forall_mem_cons.mpr ⟨closes73, List.forall_mem_cons.mpr ⟨closes75, by simp⟩⟩⟩
  · decide +kernel

private theorem closes80 : EmptyClass 614889782588491410 238318409122854060 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=47) (d:=9) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({3,47} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+9).factorization 3
  let a1 := (n+9).factorization 47
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+9≠0)
  change (∏ b ∈ (n+9).primeFactors, b^(n+9).factorization b)=n+9 at product
  rw [sup] at product
  have fac : n+9=3^a0*47^a1*1^0*1^0 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,mul_assoc])
  have tab3 : ∀ v0 v1 : Fin 3, test 3 3 47 1 1 v0 v1 0 0 [(7,2),(13,9)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,2),(13,9)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1
  have tab4 : ∀ v0 v1 : Fin 4, test 4 3 47 1 1 v0 v1 0 0 [(5,4),(13,9)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(5,4),(13,9)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1
  have g0 : a0%12=2 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=0 := merge_residue (by decide) h3_1 h4_1
  let u := 3^(a0/12)*47^(a1/12)
  apply small37 (d:=9) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)
  rw [fac,Fourteen.group 3 a0 12,Fourteen.group 47 a1 12,g0,g1]
  dsimp only [u]
  ring

private theorem closes86 : EmptyClass 614889782588491410 460725351761244570 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=47) (d:=25) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({5,47} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+25).factorization 5
  let a1 := (n+25).factorization 47
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+25≠0)
  change (∏ b ∈ (n+25).primeFactors, b^(n+25).factorization b)=n+25 at product
  rw [sup] at product
  have fac : n+25=5^a0*47^a1*1^0*1^0 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,mul_assoc])
  have tab3 : ∀ v0 v1 : Fin 3, test 3 5 47 1 1 v0 v1 0 0 [(7,4),(19,6)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,4),(19,6)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1
  have tab4 : ∀ v0 v1 : Fin 4, test 4 5 47 1 1 v0 v1 0 0 [(13,12),(17,8)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(13,12),(17,8)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1
  have g0 : a0%12=2 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=0 := merge_residue (by decide) h3_1 h4_1
  let u := 5^(a0/12)*47^(a1/12)
  apply small37 (d:=25) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)
  rw [fac,Fourteen.group 5 a0 12,Fourteen.group 47 a1 12,g0,g1]
  dsimp only [u]
  ring

private theorem closes93 : EmptyClass 32589158477190044730 25317971881934301570 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=37) (d:=34) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({2,17,37} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+34).factorization 2
  let a1 := (n+34).factorization 17
  let a2 := (n+34).factorization 37
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+34≠0)
  change (∏ b ∈ (n+34).primeFactors, b^(n+34).factorization b)=n+34 at product
  rw [sup] at product
  have fac : n+34=2^a0*17^a1*37^a2*1^0 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,a2,mul_assoc])
  have tab3 : ∀ v0 v1 v2 : Fin 3, test 3 2 17 37 1 v0 v1 v2 0 [(7,6),(19,15),(43,34)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1,h3_2⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩ ⟨a2%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,6),(19,15),(43,34)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1 h3_2
  have tab4 : ∀ v0 v1 v2 : Fin 4, test 4 2 17 37 1 v0 v1 v2 0 [(5,4),(13,8),(53,34)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1,h4_2⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩ ⟨a2%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(5,4),(13,8),(53,34)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1 h4_2
  have g0 : a0%12=1 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=1 := merge_residue (by decide) h3_1 h4_1
  have g2 : a2%12=0 := merge_residue (by decide) h3_2 h4_2
  have hit : 37∣n+34 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 37 ∣ 32589158477190044730)).add_right 34).trans (Nat.modEq_zero_iff_dvd.mpr (by decide : 37 ∣ 25317971881934301570+34)))
  let u := 2^(a0/12)*17^(a1/12)*37^(a2/12)
  apply ThirtyFourAt37.obstruct (z:=u) big sol hit
  rw [fac,Fourteen.group 2 a0 12,Fourteen.group 17 a1 12,Fourteen.group 37 a2 12,g0,g1,g2]
  dsimp only [u]
  ring

private def leaves99 : Array FastShard.Template := #[
  (⟨42,53,[(19,1),(37,1),(61,1)],1,3,0,0⟩,[2,3,7,53]),
  (⟨34,37,[(5,1),(53,2),(61,1)],1,4,0,0⟩,[2,17,37]),
  (⟨34,37,[(19,2),(31,1),(43,2),(61,1)],1,3,0,0⟩,[2,17,37]),
  (⟨34,37,[(11,1),(31,4),(41,2),(61,1)],1,5,0,0⟩,[2,17,37])]
private def v99 : TreeVerifier.Node := ⟨61,#[-1,0,-2,-2,-2,-2,-2,-2,-2,-3,-2,-2,-3,-2,-4,-2,-2,-2,-3,-3,-2,-3,-3,-2,-2,-4,-2,-2,-2,-2,0,-2,-2,-4,0,-2,-2,-4,-3,-3,-2,-2,0,-2,-2,-2,-2,-2,-3,-2,-2,-2,-2,-3,-2,-2,-2,-2,-2,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,37,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes99 : EmptyClass 1922760350154212639070 1309822727709292857060 := by
  apply FastShard.node_sound PreparedTables.trusted leaves99 v99 (known := [])
  · simp
  · decide +kernel

private def leaves98 : Array FastShard.Template := #[
  (⟨30,47,[(17,1),(37,1),(41,1),(59,1)],1,2,0,0⟩,[2,3,5,47]),
  (⟨34,37,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,17,37]),
  (⟨42,53,[(5,1),(41,1),(59,1)],1,2,0,0⟩,[2,3,7,53]),
  (⟨24,59,[(5,2),(17,3),(37,2),(41,5)],1,8,0,0⟩,[2,3,59]),
  (⟨28,59,[(13,1),(17,3),(37,1)],1,4,0,0⟩,[2,7,59]),
  (⟨46,59,[(17,1),(47,1)],1,2,0,0⟩,[2,23,59]),
  (⟨49,59,[(3,1),(37,1)],1,2,0,0⟩,[7,59]),
  (⟨51,59,[(13,3),(37,3),(41,3),(53,1)],1,4,0,0⟩,[3,17,59])]
private def v98 : TreeVerifier.Node := ⟨59,#[1,0,-1,-1,-1,-2,-2,-2,-2,-2,-1,-1,-2,-2,-2,-2,-3,-2,-2,-2,-3,-1,-2,-1,-4,-2,-1,-2,-5,-2,0,-2,-1,-2,0,-3,-2,-3,-1,-3,-2,-1,0,-1,-2,-2,-6,-2,-2,-7,-3,-8,-2,-1,-1,-3,-3,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,37,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes98 : EmptyClass 32589158477190044730 6256388621691067860 := by
  apply FastShard.node_sound PreparedTables.trusted leaves98 v98 (known := [1309822727709292857060])
  · change ∀ T ∈ [1309822727709292857060], EmptyClass 1922760350154212639070 T
    exact List.forall_mem_cons.mpr ⟨closes99, by simp⟩
  · decide +kernel

private def leaves92 : Array FastShard.Template := #[
  (⟨30,47,[(13,3),(17,2),(37,2),(41,3),(53,1)],1,4,0,0⟩,[2,3,5,47]),
  (⟨4,53,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,53]),
  (⟨34,37,[(3,1),(41,1),(53,1)],1,2,0,0⟩,[2,17,37]),
  (⟨11,53,[(17,2),(37,1)],1,4,0,0⟩,[11,53]),
  (⟨48,53,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,53]),
  (⟨52,53,[(7,1),(31,2),(37,1)],1,3,0,0⟩,[2,13,53])]
private def v92 : TreeVerifier.Node := ⟨53,#[1,0,-1,-1,-2,-3,-3,-1,-1,-3,-3,-4,-1,-1,-1,-1,-1,-3,-3,-3,-1,-3,-1,-3,-3,-3,-1,-3,-3,-1,0,-1,-1,-3,0,-3,-1,-1,-3,-1,-3,-3,1,-3,-3,-3,-1,-3,-5,-3,-3,-3,-6],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes92 : EmptyClass 614889782588491410 107490795806153760 := by
  apply FastShard.node_sound PreparedTables.trusted leaves92 v92 (known := [25317971881934301570,6256388621691067860])
  · change ∀ T ∈ [25317971881934301570,6256388621691067860], EmptyClass 32589158477190044730 T
    exact List.forall_mem_cons.mpr ⟨closes93, List.forall_mem_cons.mpr ⟨closes98, by simp⟩⟩
  · decide +kernel

private def leaves2 : Array FastShard.Template := #[
  (⟨2,47,[(17,5),(37,2),(41,4)],1,8,0,0⟩,[2,47]),
  (⟨34,37,[(47,1)],1,2,0,0⟩,[2,17,37]),
  (⟨6,47,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,47]),
  (⟨7,47,[(13,1),(37,2)],1,3,0,0⟩,[7,47]),
  (⟨10,47,[(13,1),(17,2),(37,1),(41,1)],1,4,0,0⟩,[2,5,47]),
  (⟨13,47,[(29,1),(37,1),(41,1)],1,4,0,0⟩,[13,47]),
  (⟨16,47,[(17,5),(37,2),(41,4)],1,8,0,0⟩,[2,47]),
  (⟨17,47,[(13,3),(37,1),(41,3)],1,4,0,0⟩,[17,47]),
  (⟨18,47,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,3,47]),
  (⟨20,47,[(13,1),(17,2),(37,1),(41,1)],1,4,0,0⟩,[2,5,47]),
  (⟨22,47,[(5,3),(17,1),(37,1),(41,1)],1,4,0,0⟩,[2,11,47]),
  (⟨26,47,[(29,1),(37,1),(41,1)],1,4,0,0⟩,[2,13,47]),
  (⟨27,47,[(13,1),(37,1)],1,3,0,0⟩,[3,47]),
  (⟨28,47,[(5,1),(17,2),(37,1),(41,3)],1,4,0,0⟩,[2,7,47]),
  (⟨31,47,[(17,3),(37,1)],1,4,0,0⟩,[31,47]),
  (⟨32,47,[(17,5),(37,2),(41,4)],1,8,0,0⟩,[2,47]),
  (⟨33,47,[(17,2),(37,1)],1,4,0,0⟩,[3,11,47]),
  (⟨39,47,[(17,2),(29,1),(37,1),(41,1)],1,4,0,0⟩,[3,13,47]),
  (⟨44,47,[(7,1),(19,2),(31,1),(37,2)],1,3,0,0⟩,[2,11,47]),
  (⟨45,47,[(7,1),(37,1),(41,1)],1,2,0,0⟩,[3,5,47])]
private def v2 : TreeVerifier.Node := ⟨47,#[1,0,-1,-2,-2,-2,-3,-4,-2,1,-5,-2,-2,-6,-2,-2,-7,-8,-9,-2,-10,-2,-11,-2,-2,1,-12,-13,-14,-2,1,-15,-16,-17,0,-2,-2,-2,-2,-18,-2,-2,-2,-2,-19,-20,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes2 : EmptyClass 13082761331670030 2828705152793520 := by
  apply FastShard.node_sound PreparedTables.trusted leaves2 v2 (known := [382228783771224390,238318409122854060,460725351761244570,107490795806153760])
  · change ∀ T ∈ [382228783771224390,238318409122854060,460725351761244570,107490795806153760], EmptyClass 614889782588491410 T
    exact List.forall_mem_cons.mpr ⟨closes3, List.forall_mem_cons.mpr ⟨closes80, List.forall_mem_cons.mpr ⟨closes86, List.forall_mem_cons.mpr ⟨closes92, by simp⟩⟩⟩⟩
  · decide +kernel

private def leaves1 : Array FastShard.Template := #[
  (⟨2,43,[(17,1),(37,2)],1,8,0,0⟩,[2,43]),
  (⟨34,37,[(5,1),(41,1),(43,1)],1,2,0,0⟩,[2,17,37]),
  (⟨4,43,[(17,1),(37,2)],1,8,0,0⟩,[2,43]),
  (⟨5,43,[(7,1),(37,2)],1,3,0,0⟩,[5,43]),
  (⟨6,43,[(5,1),(17,3),(37,1)],1,4,0,0⟩,[2,3,43]),
  (⟨7,43,[(13,1),(19,1),(37,2)],1,3,0,0⟩,[7,43]),
  (⟨8,43,[(17,1),(37,2)],1,8,0,0⟩,[2,43]),
  (⟨12,43,[(5,1),(17,3),(37,1)],1,4,0,0⟩,[2,3,43]),
  (⟨14,43,[(5,1),(17,1),(37,1)],1,4,0,0⟩,[2,7,43]),
  (⟨15,43,[(7,2),(19,2),(31,1),(37,2)],1,3,0,0⟩,[3,5,43]),
  (⟨16,43,[(17,1),(37,2)],1,8,0,0⟩,[2,43]),
  (⟨22,43,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,11,43]),
  (⟨26,43,[(17,3),(37,2),(41,2)],1,8,0,0⟩,[2,13,43]),
  (⟨27,43,[(7,1),(37,1)],1,3,0,0⟩,[3,43]),
  (⟨29,43,[(19,3),(31,6),(37,1)],1,9,0,0⟩,[29,43]),
  (⟨31,43,[(5,1),(17,3),(37,1)],1,4,0,0⟩,[31,43]),
  (⟨32,43,[(17,1),(37,2)],1,8,0,0⟩,[2,43]),
  (⟨35,43,[(17,1),(29,1),(37,1),(41,3)],1,4,0,0⟩,[5,7,43]),
  (⟨38,43,[(17,5),(37,2),(41,4)],1,8,0,0⟩,[2,19,43]),
  (⟨40,43,[(13,2),(17,1),(29,3),(37,1)],1,4,0,0⟩,[2,5,43])]
private def v1 : TreeVerifier.Node := ⟨43,#[1,0,-1,-2,-3,-4,-5,-6,-7,-2,-2,-2,-8,-2,-9,-10,-11,-2,-2,-2,-2,-2,-12,-2,-2,-2,-13,-14,-2,-15,-2,-16,-17,-2,0,-18,-2,-2,-19,-2,-20,-2,-2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0]⟩
theorem closes1 : EmptyClass 304250263527210 90452781048630 := by
  apply FastShard.node_sound PreparedTables.trusted leaves1 v1 (known := [2828705152793520])
  · change ∀ T ∈ [2828705152793520], EmptyClass 13082761331670030 T
    exact List.forall_mem_cons.mpr ⟨closes2, by simp⟩
  · decide +kernel

private def leaves0 : Array FastShard.Template := #[
  (⟨34,37,[(7,1),(41,1)],1,2,0,0⟩,[2,17,37]),
  (⟨4,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,41]),
  (⟨5,41,[(13,6),(19,7),(37,1)],1,9,0,0⟩,[5,41]),
  (⟨6,41,[(17,1),(29,1),(37,1)],1,4,0,0⟩,[2,3,41]),
  (⟨34,37,[(5,1),(13,1),(41,1)],1,4,0,0⟩,[2,17,37]),
  (⟨21,41,[(5,2),(13,2),(37,1)],1,4,0,0⟩,[3,7,41]),
  (⟨22,41,[(5,3),(17,2),(37,1)],1,4,0,0⟩,[2,11,41]),
  (⟨23,41,[(17,3),(29,3),(37,1)],1,4,0,0⟩,[23,41]),
  (⟨27,41,[(7,3),(19,4),(37,1)],1,9,0,0⟩,[3,41]),
  (⟨31,41,[(3,1),(17,1),(37,1)],1,2,0,0⟩,[31,41]),
  (⟨37,41,[(3,1),(17,1)],1,2,0,0⟩,[41])]
private def v0 : TreeVerifier.Node := ⟨41,#[1,0,-1,-1,-2,-3,-4,-5,-5,-1,-5,-1,-5,-1,-1,-5,-1,-5,-1,-5,-5,-6,-7,-8,-1,-1,-1,-9,-5,-1,-1,-10,-1,-1,0,-1,-1,-11,-1,-1,-5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 7420738134810 1403923430910 := by
  apply FastShard.node_sound PreparedTables.trusted leaves0 v0 (known := [90452781048630])
  · change ∀ T ∈ [90452781048630], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes1, by simp⟩
  · decide +kernel

theorem closed : EmptyClass 7420738134810 1403923430910 := @closes0
end Erdos889.ShortTwelfth.P37K34
#print axioms Erdos889.ShortTwelfth.P37K34.closed
