import E889TwelfthTree

/-! Exhaustive short tree for a missing 31. -/
namespace Erdos889.ShortTwelfth.K30
open ResidueBranches TwelfthTree
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem closes2 : EmptyClass 304250263527210 215919541858020 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=31) (d:=30) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({2,3,5,31} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+30).factorization 2
  let a1 := (n+30).factorization 3
  let a2 := (n+30).factorization 5
  let a3 := (n+30).factorization 31
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+30≠0)
  change (∏ b ∈ (n+30).primeFactors, b^(n+30).factorization b)=n+30 at product
  rw [sup] at product
  have fac : n+30=2^a0*3^a1*5^a2*31^a3 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,a2,a3,mul_assoc])
  have tab3 : ∀ v0 v1 v2 v3 : Fin 3, test 3 2 3 5 31 v0 v1 v2 v3 [(7,2),(13,4),(19,11),(37,30)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=1 ∧ v3.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1,h3_2,h3_3⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩ ⟨a2%3,Nat.mod_lt _ (by decide)⟩ ⟨a3%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,2),(13,4),(19,11),(37,30)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1 h3_2 h3_3
  have tab4 : ∀ v0 v1 v2 v3 : Fin 4, test 4 2 3 5 31 v0 v1 v2 v3 [(13,4),(17,13),(29,1),(41,30)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=1 ∧ v3.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1,h4_2,h4_3⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩ ⟨a2%4,Nat.mod_lt _ (by decide)⟩ ⟨a3%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(13,4),(17,13),(29,1),(41,30)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1 h4_2 h4_3
  have g0 : a0%12=1 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=1 := merge_residue (by decide) h3_1 h4_1
  have g2 : a2%12=1 := merge_residue (by decide) h3_2 h4_2
  have g3 : a3%12=0 := merge_residue (by decide) h3_3 h4_3
  let u := 2^(a0/12)*3^(a1/12)*5^(a2/12)*31^(a3/12)
  apply impossible (d:=30) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)
  rw [fac,Fourteen.group 2 a0 12,Fourteen.group 3 a1 12,Fourteen.group 5 a2 12,Fourteen.group 31 a3 12,g0,g1,g2,g3]
  dsimp only [u]
  ring

private def leaves1 : Array TreeVerifier.Leaf := #[
  ⟨2,41,[(31,1)],1,2,0,0⟩,
  ⟨3,41,[(13,1),(17,1),(31,1)],1,2,0,0⟩,
  ⟨4,41,[(19,2),(31,1),(37,1)],1,3,0,0⟩,
  ⟨30,31,[(11,1),(13,1),(17,1),(41,1)],1,2,0,0⟩,
  ⟨6,41,[(5,1),(17,1),(29,1),(31,1)],1,2,0,0⟩,
  ⟨8,41,[(19,2),(31,1),(37,1)],1,3,0,0⟩,
  ⟨11,41,[(7,1),(19,1),(31,1)],1,3,0,0⟩,
  ⟨13,41,[(5,1),(31,1)],1,2,0,0⟩,
  ⟨15,41,[(13,1),(17,1),(31,1)],1,2,0,0⟩,
  ⟨16,41,[(31,1)],1,2,0,0⟩,
  ⟨17,41,[(5,1),(31,1)],1,2,0,0⟩,
  ⟨18,41,[(7,1),(19,1),(31,1)],1,3,0,0⟩,
  ⟨19,41,[(7,2),(31,1),(37,2)],1,3,0,0⟩,
  ⟨23,41,[(31,1),(37,2)],1,3,0,0⟩,
  ⟨24,41,[(5,1),(17,1),(29,1),(31,1)],1,2,0,0⟩,
  ⟨27,41,[(13,1),(17,1),(31,1)],1,2,0,0⟩,
  ⟨33,41,[(13,1),(17,1),(23,1),(31,1)],1,2,0,0⟩,
  ⟨36,41,[(5,1),(17,1),(29,1),(31,1)],1,2,0,0⟩,
  ⟨37,41,[(5,1),(31,1)],1,2,0,0⟩]
private def v1 : TreeVerifier.Node := ⟨41,#[1,0,-1,-2,-3,-4,-5,-4,-6,-4,-4,-7,-4,-8,-4,-9,-10,-11,-12,-13,-4,-4,-4,-14,-15,-4,-4,-16,-4,-4,0,-4,-4,-17,-4,-4,-18,-19,-4,-4,-4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes1 : EmptyClass 7420738134810 718135948530 := by
  apply TreeShard.node_sound PreparedTables.trusted leaves1 v1 (known := [215919541858020])
  · change ∀ T ∈ [215919541858020], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes2, by simp⟩
  · decide +kernel

private theorem closes244 : EmptyClass 7420738134810 3927103790610 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=37) (d:=9) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({3,37} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+9).factorization 3
  let a1 := (n+9).factorization 37
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+9≠0)
  change (∏ b ∈ (n+9).primeFactors, b^(n+9).factorization b)=n+9 at product
  rw [sup] at product
  have fac : n+9=3^a0*37^a1*1^0*1^0 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,mul_assoc])
  have tab3 : ∀ v0 v1 : Fin 3, test 3 3 37 1 1 v0 v1 0 0 [(7,2),(13,9)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,2),(13,9)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1
  have tab4 : ∀ v0 v1 : Fin 4, test 4 3 37 1 1 v0 v1 0 0 [(5,4),(13,9)]=true →
      v0.val=2 ∧ v1.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(5,4),(13,9)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1
  have g0 : a0%12=2 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=0 := merge_residue (by decide) h3_1 h4_1
  let u := 3^(a0/12)*37^(a1/12)
  apply impossible (d:=9) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)
  rw [fac,Fourteen.group 3 a0 12,Fourteen.group 37 a1 12,g0,g1]
  dsimp only [u]
  ring

private theorem closes246 : EmptyClass 304250263527210 141912721000050 := by
  intro n big sol res
  have sup := GcdSupport.explicit (q:=31) (d:=30) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({2,3,5,31} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  let a0 := (n+30).factorization 2
  let a1 := (n+30).factorization 3
  let a2 := (n+30).factorization 5
  let a3 := (n+30).factorization 31
  have product := Nat.prod_factorization_pow_eq_self (by omega : n+30≠0)
  change (∏ b ∈ (n+30).primeFactors, b^(n+30).factorization b)=n+30 at product
  rw [sup] at product
  have fac : n+30=2^a0*3^a1*5^a2*31^a3 := product.symm.trans (by
    norm_num [Finset.prod_insert,a0,a1,a2,a3,mul_assoc])
  have tab3 : ∀ v0 v1 v2 v3 : Fin 3, test 3 2 3 5 31 v0 v1 v2 v3 [(7,2),(13,4),(19,11),(37,4)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=1 ∧ v3.val=0 := by decide +kernel
  obtain ⟨h3_0,h3_1,h3_2,h3_3⟩ := tab3 ⟨a0%3,Nat.mod_lt _ (by decide)⟩ ⟨a1%3,Nat.mod_lt _ (by decide)⟩ ⟨a2%3,Nat.mod_lt _ (by decide)⟩ ⟨a3%3,Nat.mod_lt _ (by decide)⟩
    (sound (m:=3) (rows:=[(7,2),(13,4),(19,11),(37,4)]) (by decide +kernel) res fac)
  dsimp only at h3_0 h3_1 h3_2 h3_3
  have tab4 : ∀ v0 v1 v2 v3 : Fin 4, test 4 2 3 5 31 v0 v1 v2 v3 [(13,4),(17,13),(29,1),(41,30)]=true →
      v0.val=1 ∧ v1.val=1 ∧ v2.val=1 ∧ v3.val=0 := by decide +kernel
  obtain ⟨h4_0,h4_1,h4_2,h4_3⟩ := tab4 ⟨a0%4,Nat.mod_lt _ (by decide)⟩ ⟨a1%4,Nat.mod_lt _ (by decide)⟩ ⟨a2%4,Nat.mod_lt _ (by decide)⟩ ⟨a3%4,Nat.mod_lt _ (by decide)⟩
    (sound (m:=4) (rows:=[(13,4),(17,13),(29,1),(41,30)]) (by decide +kernel) res fac)
  dsimp only at h4_0 h4_1 h4_2 h4_3
  have g0 : a0%12=1 := merge_residue (by decide) h3_0 h4_0
  have g1 : a1%12=1 := merge_residue (by decide) h3_1 h4_1
  have g2 : a2%12=1 := merge_residue (by decide) h3_2 h4_2
  have g3 : a3%12=0 := merge_residue (by decide) h3_3 h4_3
  let u := 2^(a0/12)*3^(a1/12)*5^(a2/12)*31^(a3/12)
  apply impossible (d:=30) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)
  rw [fac,Fourteen.group 2 a0 12,Fourteen.group 3 a1 12,Fourteen.group 5 a2 12,Fourteen.group 31 a3 12,g0,g1,g2,g3]
  dsimp only [u]
  ring

private def leaves245 : Array TreeVerifier.Leaf := #[
  ⟨26,37,[(11,4),(41,1)],1,5,0,0⟩,
  ⟨26,37,[(5,1),(29,1),(41,1)],1,4,0,0⟩,
  ⟨30,31,[(11,1),(13,1),(17,1),(41,1)],1,2,0,0⟩,
  ⟨11,41,[(17,2),(37,1)],1,4,0,0⟩]
private def v245 : TreeVerifier.Node := ⟨41,#[1,0,-1,-2,-1,-3,-2,-3,-2,-3,-3,-4,-3,-2,-3,-2,-2,-2,-2,-2,-3,-3,-3,-2,-2,-3,0,-2,-3,-3,0,-3,-3,-2,-3,-3,-2,-2,-3,-3,-3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,31,0,0,0,0,0,0,0,0,0,0]⟩
theorem closes245 : EmptyClass 7420738134810 918696438660 := by
  apply TreeShard.node_sound PreparedTables.trusted leaves245 v245 (known := [141912721000050])
  · change ∀ T ∈ [141912721000050], EmptyClass 304250263527210 T
    exact List.forall_mem_cons.mpr ⟨closes246, by simp⟩
  · decide +kernel

private def leaves0 : Array TreeVerifier.Leaf := #[
  ⟨2,37,[(17,1),(31,1)],1,2,0,0⟩,
  ⟨3,37,[(17,1),(31,1)],1,2,0,0⟩,
  ⟨30,31,[(13,1),(29,2),(37,1)],1,4,0,0⟩,
  ⟨5,37,[(29,1),(31,1)],1,2,0,0⟩,
  ⟨19,37,[(7,1),(31,1)],1,3,0,0⟩,
  ⟨27,37,[(17,1),(31,1)],1,2,0,0⟩,
  ⟨31,37,[(5,1),(17,3)],1,4,0,0⟩]
private def v0 : TreeVerifier.Node := ⟨37,#[1,0,-1,-2,-3,-4,-3,-3,-3,1,-3,-3,-3,-3,-3,-3,-3,-3,-3,-5,-3,-3,-3,-3,-3,-3,1,-6,-3,-3,0,-7,-3,-3,-3,-3,-3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0]⟩
theorem closes0 : EmptyClass 200560490130 116454478140 := by
  apply TreeShard.node_sound PreparedTables.trusted leaves0 v0 (known := [718135948530,3927103790610,918696438660])
  · change ∀ T ∈ [718135948530,3927103790610,918696438660], EmptyClass 7420738134810 T
    exact List.forall_mem_cons.mpr ⟨closes1, List.forall_mem_cons.mpr ⟨closes244, List.forall_mem_cons.mpr ⟨closes245, by simp⟩⟩⟩
  · decide +kernel

theorem closed : EmptyClass 200560490130 116454478140 := @closes0
end Erdos889.ShortTwelfth.K30
#print axioms Erdos889.ShortTwelfth.K30.closed
