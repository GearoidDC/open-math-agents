import E889TwelfthGap
import E889TwelfthTree

/-! Twelfth-power exclusions from a certified residue of n. -/
namespace Erdos889.TwelfthTree

private theorem root_large {n d u : ℕ} (big : 330<n) (shape : n+d=d*u^12) : 1<u := by
  by_contra! small
  have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left small 12)
  simp only [one_pow,mul_one] at h
  omega

theorem gap {n D R d u : ℕ} (res : Nat.ModEq D n R) (big : 330<n) (sol : v_l 1 n=1)
    (pos : 0<d)
    (tab : ∀ q : Fin (2*d+1), q.val.Prime → 8∣q.val-1 → q.val∣D ∧ ¬q.val∣R+2*d)
    (shape : n+d=d*u^12) : False := by
  apply TwelfthGap.obstruct pos (root_large big shape) shape _ sol
  intro q prime le eight hit
  obtain ⟨dv,avoid⟩ := tab ⟨q,by omega⟩ prime eight
  exact avoid (Nat.modEq_zero_iff_dvd.mp (((res.of_dvd dv).add_right (2*d)).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hit)))

theorem small37 {n D R d u : ℕ} (res : Nat.ModEq D n R) (contains : 37∣D)
    (miss : ¬37∣R) (big : 330<n) (sol : v_l 1 n=1) (pos : 0<d) (small : d≤30)
    (shape : n+d=d*u^12) : False := by
  obtain ⟨large,_,div,_⟩ := Multiples.further_solutions_40 big sol
  have prime : (n+1).Prime := by
    rcases PowerPairs.large_successor big sol with h|⟨p,pp,he⟩
    · exact h
    · have dn := (by decide : 37∣29682952539240).trans
        (SquareThirtySeven.square_multiple_of_29682952539240 big pp he sol)
      exact (miss (Nat.modEq_zero_iff_dvd.mp ((res.of_dvd contains).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn)))).elim
  exact PrimeTwentyNine.no_twelfth_through_thirty pos small (by omega)
    ((by decide : 9699690∣6469693230).trans div) prime (root_large big shape) shape sol

end Erdos889.TwelfthTree
#print axioms Erdos889.TwelfthTree.gap
#print axioms Erdos889.TwelfthTree.small37
