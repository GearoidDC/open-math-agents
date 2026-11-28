import E889FourteenOldPrimes

/-! Single linear character certificates for old primes at the Sophie Germain offset. -/
namespace Erdos889.LaterQuartics.K21
open ResidueBranches TreeVerifier

private theorem no37 : EmptyClass 7420738134810 2568468212310 :=
  leaf_sound PreparedTables.trusted ⟨21,31,[(13,1),(19,1),(37,2)],1,3,0,0⟩ (by decide +kernel)

private theorem no41 : EmptyClass 8222980095330 2367907722180 :=
  leaf_sound PreparedTables.trusted ⟨23,41,[(17,1),(29,1),(31,1)],1,2,0,0⟩ (by decide +kernel)

private theorem no73 : EmptyClass 14640915779490 5977996544520 :=
  leaf_sound PreparedTables.trusted ⟨32,73,[(17,1),(31,1)],1,2,0,0⟩ (by decide +kernel)

private theorem no89 : EmptyClass 17849883621570 16407142031280 :=
  leaf_sound PreparedTables.trusted ⟨21,31,[(5,4),(13,6),(17,3),(89,1)],1,8,0,0⟩ (by decide +kernel)

private theorem no97 : EmptyClass 19454367542610 13398734679330 :=
  leaf_sound PreparedTables.trusted ⟨8,97,[(31,1)],1,3,0,0⟩ (by decide +kernel)

private theorem no101 : EmptyClass 20256609503130 17811065462190 :=
  leaf_sound PreparedTables.trusted ⟨4,101,[(31,1)],1,3,0,0⟩ (by decide +kernel)

theorem away {n p : ℕ} (res : Nat.ModEq 200560490130 n 161742330750)
    (big : 330<n) (sol : v_l 1 n=1) (hp : p∈([37,41,73,89,97,101] : List ℕ)) : ¬p∣n+105 := by
  intro hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact no37 big sol (Fourteen.lift_residue (S:=2568468212310) (by decide) (by decide) (by decide) res hit)
  · exact no41 big sol (Fourteen.lift_residue (S:=2367907722180) (by decide) (by decide) (by decide) res hit)
  · exact no73 big sol (Fourteen.lift_residue (S:=5977996544520) (by decide) (by decide) (by decide) res hit)
  · exact no89 big sol (Fourteen.lift_residue (S:=16407142031280) (by decide) (by decide) (by decide) res hit)
  · exact no97 big sol (Fourteen.lift_residue (S:=13398734679330) (by decide) (by decide) (by decide) res hit)
  · exact no101 big sol (Fourteen.lift_residue (S:=17811065462190) (by decide) (by decide) (by decide) res hit)

end Erdos889.LaterQuartics.K21
#print axioms Erdos889.LaterQuartics.K21.away
