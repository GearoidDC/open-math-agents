import E889HighPanelPacking
import E889HighPanelB23087E5InputsCharacters

/-! The lower quintic panel has nineteen 10-bit lanes. Each of the 55 dot
product terms is at most 16, and adding an erased row still fits a lane. -/
namespace Erdos889.HighPanel.B23087E5

private theorem layouts : ∀ j : Fin 55, layoutOK panel j.val=true := by decide +kernel

private theorem row_at {w : Row} (mem : w∈panel.rows) :
    ∃ j : Fin 55, panel.rows[j.val]?.getD default=w := by
  obtain ⟨j,bound,rfl⟩ := Array.mem_iff_getElem.mp mem
  exact ⟨⟨j,bound⟩,by simp [Array.getElem?_eq_getElem bound]⟩

theorem fits : FitsLayout panel := by
  intro w hw
  obtain ⟨j,rfl⟩ := row_at hw
  exact (of_decide_eq_true (layouts j)).1

theorem weight_bound {w : Row} (mem : w∈panel.rows) {j : ℕ} (hj : j<panel.dimensions) :
    weight panel w j ≤ 4 := by
  obtain ⟨i,rfl⟩ := row_at mem
  exact Nat.le_of_lt_succ ((of_decide_eq_true (layouts i)).2 ⟨j,hj⟩)

theorem log_bound {w : Row} (mem : w∈panel.rows) (b : ℕ) : logAt panel w b≤4 := by
  obtain ⟨j,rfl⟩ := row_at mem
  have obs := row_observation panel (characters_checked j.val (Nat.zero_le _) j.isLt) b
  exact Nat.le_of_lt_succ obs.2.2.2.2.1

theorem dot_bound (b : ℕ) {j : ℕ} (hj : j<panel.dimensions) : naturalDot panel b j ≤ 880 := by
  let xs := panel.rows.toList.map fun w => weight panel w j*logAt panel w b
  have each (x : ℕ) (hx : x∈xs) : x≤16 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_le_mul (weight_bound (Array.mem_toList_iff.mp hw) hj) (log_bound (Array.mem_toList_iff.mp hw) b)
  have length : xs.length=55 := by simp only [xs,List.length_map,Array.length_toList]; rfl
  have h := List.sum_le_card_nsmul xs 16 each
  rw [length] at h
  exact h

theorem dot_lane (b : ℕ) {i : ℕ} (hi : i<panel.dimensions) :
    digit panel.laneWidth (projected panel b) i = naturalDot panel b i := by
  exact projected_lane panel fits b i (fun j hj => (dot_bound b hj).trans_lt (by decide)) hi

theorem erased_lane (b : ℕ) (a : Fin 5) {w : Row} (hw : w∈panel.rows) {i : ℕ} (hi : i<panel.dimensions) :
    digit panel.laneWidth (projected panel b+a.val*w.weights) i = naturalDot panel b i+a.val*weight panel w i := by
  apply affine_lane panel fits b i a.val w hw _ hi
  intro j hj
  have bd := Nat.add_le_add (dot_bound b hj) (Nat.mul_le_mul (Nat.le_of_lt_succ a.isLt) (weight_bound hw hj))
  exact bd.trans_lt (by decide)

end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.dot_lane
#print axioms Erdos889.HighPanel.B23087E5.erased_lane
