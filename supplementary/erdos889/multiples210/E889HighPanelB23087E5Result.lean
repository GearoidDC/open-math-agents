import E889HighPanelB23087E5Sorted
import E889HighPanelB23087E5Ordinary
import E889HighPanelB23087E5Erasure

/-! Every high prime in the lower order-five panel has a nonzero projected
code distinct from every smaller prime's code and every possible erasure. -/
namespace Erdos889.HighPanel.B23087E5

theorem verified_columns {i : ℕ} (lim : i<2543) (lo : 6500<panel.bases.get i) :
    ordinaryCode panel i≠0 ∧
      (∀ j, j<2543 → panel.bases.get j<panel.bases.get i → ordinaryCode panel i≠ordinaryCode panel j) ∧
      (∀ j, j<330 → ordinaryCode panel i≠extraCode panel j) := by
  have inj := dictionary_injective panel (fun j h => sorted_checked j (Nat.zero_le _) (by
    change j+1<2818 at h
    omega))
  have check_i := ordinary_checked i (Nat.zero_le _) lim
  have high : panel.low<panel.bases.get i := lo
  refine ⟨ordinary_nonzero panel check_i high,?_,?_⟩
  · intro j lj lt
    exact ordinary_separates panel inj check_i (ordinary_checked j (Nat.zero_le _) lj) high lt
  · intro j lj
    have rows : ∀ a : Fin 330, extraBase panel a.val≤6500 := by decide +kernel
    apply extra_separates panel inj check_i (erasure_checked j (Nat.zero_le _) lj) high
    exact (rows ⟨j,lj⟩).trans_lt lo

end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.verified_columns
