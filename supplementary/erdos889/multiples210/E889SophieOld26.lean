import E889FourteenOldPrimes

/-! Single linear character certificates for old primes at the Sophie Germain offset. -/
namespace Erdos889.LaterQuartics.K26
open ResidueBranches TreeVerifier

private theorem no37 : EmptyClass 7420738134810 4593482193300 :=
  leaf_sound PreparedTables.trusted ⟨26,31,[(7,6),(19,5),(37,1)],1,9,0,0⟩ (by decide +kernel)

private theorem no41 : EmptyClass 8222980095330 582272390700 :=
  leaf_sound PreparedTables.trusted ⟨7,41,[(31,1)],1,2,0,0⟩ (by decide +kernel)

private theorem no53 : EmptyClass 10629705976890 4994603173560 :=
  leaf_sound PreparedTables.trusted ⟨24,53,[(7,1),(13,1),(31,1)],1,3,0,0⟩ (by decide +kernel)

private theorem no61 : EmptyClass 12234189897930 582272390700 :=
  leaf_sound PreparedTables.trusted ⟨8,61,[(17,1),(31,1)],1,2,0,0⟩ (by decide +kernel)

private theorem no73 : EmptyClass 14640915779490 7401329055120 :=
  leaf_sound PreparedTables.trusted ⟨26,31,[(7,1),(19,2),(73,1)],1,3,0,0⟩ (by decide +kernel)

private theorem no97 : EmptyClass 19454367542610 6398526604470 :=
  leaf_sound PreparedTables.trusted ⟨26,31,[(7,2),(19,1),(97,1)],1,3,0,0⟩ (by decide +kernel)

private theorem no101 : EmptyClass 20256609503130 17228793071490 :=
  leaf_sound PreparedTables.trusted ⟨29,101,[(31,1)],1,3,0,0⟩ (by decide +kernel)

private theorem no113 : EmptyClass 22663335384690 17028232581360 :=
  leaf_sound PreparedTables.trusted ⟨17,113,[(13,2),(19,1),(31,1)],1,3,0,0⟩ (by decide +kernel)

theorem away {n p : ℕ} (res : Nat.ModEq 200560490130 n 181151410440)
    (big : 330<n) (sol : v_l 1 n=1) (hp : p∈([37,41,53,61,73,97,101,113] : List ℕ)) : ¬p∣n+130 := by
  intro hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no37 big sol (Fourteen.lift_residue (S:=4593482193300) (by decide) (by decide) (by decide) res hit)
  · exact no41 big sol (Fourteen.lift_residue (S:=582272390700) (by decide) (by decide) (by decide) res hit)
  · exact no53 big sol (Fourteen.lift_residue (S:=4994603173560) (by decide) (by decide) (by decide) res hit)
  · exact no61 big sol (Fourteen.lift_residue (S:=582272390700) (by decide) (by decide) (by decide) res hit)
  · exact no73 big sol (Fourteen.lift_residue (S:=7401329055120) (by decide) (by decide) (by decide) res hit)
  · exact no97 big sol (Fourteen.lift_residue (S:=6398526604470) (by decide) (by decide) (by decide) res hit)
  · exact no101 big sol (Fourteen.lift_residue (S:=17228793071490) (by decide) (by decide) (by decide) res hit)
  · exact no113 big sol (Fourteen.lift_residue (S:=17028232581360) (by decide) (by decide) (by decide) res hit)

end Erdos889.LaterQuartics.K26
#print axioms Erdos889.LaterQuartics.K26.away
