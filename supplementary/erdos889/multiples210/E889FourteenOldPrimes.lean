import E889FourteenPowers
import E889TreeVerifier
import E889PreparedTables

/-! The four possible additional small primes of the Sophie Germain factors at 70. -/
namespace Erdos889.Fourteen
open ResidueBranches TreeVerifier

theorem lift_residue {D R q j S n : ℕ} (cop : D.Coprime q) (agree : Nat.ModEq D R S)
    (atS : q∣S+j) (res : Nat.ModEq D n R) (hit : q∣n+j) : Nat.ModEq (D*q) n S := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  exact ⟨res.trans agree, Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hit).trans (Nat.modEq_zero_iff_dvd.mpr atS).symm)⟩

private theorem no37 : EmptyClass 7420738134810 4185891519810 :=
  leaf_sound PreparedTables.trusted ⟨14,31,[(13,1),(37,2)],1,3,0,0⟩ (by decide +kernel)

private theorem no61 : EmptyClass 12234189897930 11606629654620 :=
  leaf_sound PreparedTables.trusted ⟨9,61,[(17,1),(31,1)],1,2,0,0⟩ (by decide +kernel)

theorem away {n p : ℕ} (res : Nat.ModEq 200560490130 n 174681717210)
    (big : 330<n) (sol : v_l 1 n=1) (succ : (n+1).Prime)
    (hp : p∈([37,41,53,61] : List ℕ)) : ¬p∣n+70 := by
  intro hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact no37 big sol (lift_residue (S:=4185891519810) (by decide) (by decide) (by decide) res hit)
  · have h : 41∣n+29 := by
      rw [show n+70=(n+29)+41 by omega] at hit
      exact (Nat.dvd_add_iff_left (dvd_refl 41)).mpr hit
    exact no_twelfth (by decide) big sol succ h
  · have h : 53∣n+17 := by
      rw [show n+70=(n+17)+53 by omega] at hit
      exact (Nat.dvd_add_iff_left (dvd_refl 53)).mpr hit
    exact no_twelfth (by decide) big sol succ h
  · exact no61 big sol (lift_residue (S:=11606629654620) (by decide) (by decide) (by decide) res hit)

end Erdos889.Fourteen
#print axioms Erdos889.Fourteen.away
