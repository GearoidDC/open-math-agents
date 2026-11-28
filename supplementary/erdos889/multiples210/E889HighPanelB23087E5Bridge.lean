import E889HighPanelB23087E5Layout
import E889HighPanelB23087E5Result
import E889HighPanelB23087E5InputsFixed
import E889HighPanelLinear
import Mathlib.NumberTheory.PrimeCounting

/-! Every certified integer comparison in the lower quintic panel gives a
comparison of actual field-valued projective directions. -/
namespace Erdos889.HighPanel.B23087E5

theorem transform_actual (b : ℕ) : transform5 panel (raw5 panel b)=vector5 panel (projected panel b) :=
  transform_eq_vector panel b (fun i => dot_lane b i.isLt)

theorem transforms_fixed {b : ℕ} (mem : b∈Nat.primesLE 151) : transform5 panel (raw5 panel b)=0 := by
  obtain ⟨low,prime⟩ := Nat.mem_primesLE.mp mem
  obtain ⟨j,match_b⟩ := fixed_prime_coverage ⟨b,by omega⟩ prime
  have ok : killsOK panel b=true := by
    change _=b at match_b
    rw [←match_b]
    exact fixed_checked j.val (Nat.zero_le _) j.isLt
  rw [transform_actual]
  funext i
  have z := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
  exact (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp z))

theorem unique_rows : Function.Injective (moduli panel) := by
  unfold Function.Injective
  decide +kernel

private theorem extra_at (j : Fin panel.rows.size) (a : Fin 6) :
    extraCode panel (j.val*6+a.val)=code panel (if a.val=5 then panel.rows[j].weights
      else projected panel (moduli panel j)+a.val*panel.rows[j].weights) := by
  unfold extraCode
  change code panel (if (j.val*6+a.val)%6=5 then (panel.rows[(j.val*6+a.val)/6]?.getD default).weights
    else projected panel (panel.rows[(j.val*6+a.val)/6]?.getD default).q +
      ((j.val*6+a.val)%6)*(panel.rows[(j.val*6+a.val)/6]?.getD default).weights) = _
  have div : (j.val*6+a.val)/6=j.val := by omega
  have rem : (j.val*6+a.val)%6=a.val := by omega
  simp only [div,rem,Array.getElem?_eq_getElem j.isLt,Option.getD_some,moduli]
  rfl

private theorem vector_affine (j : Fin panel.rows.size) (a : ZMod 5) :
    vector5 panel (projected panel (moduli panel j)+a.val*panel.rows[j].weights)=
      vector5 panel (projected panel (moduli panel j))+a • vector5 panel panel.rows[j].weights := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vector5]
  have e := erased_lane (moduli panel j) ⟨a.val,ZMod.val_lt a⟩ (w:=panel.rows[j]) (Array.getElem_mem j.isLt) i.isLt
  change digit panel.laneWidth (projected panel (moduli panel j)+a.val*panel.rows[j].weights) i.val =
    naturalDot panel (moduli panel j) i.val + a.val * weight panel panel.rows[j] i.val at e
  rw [e,dot_lane (moduli panel j) i.isLt]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,weight]

theorem field_comparisons {p r : ℕ} (listedP : ∃ i, i<2543 ∧ panel.bases.get i=p)
    (listedR : ∃ j, j<2543 ∧ panel.bases.get j=r) (lo : 6500<p) (less : r<p) :
    transform5 panel (raw5 panel p) ≠ 0 ∧
    ProjectiveSieve.key (transform5 panel (raw5 panel p)) ≠
      ProjectiveSieve.key (transform5 panel (ProjectiveSieve.errorColumn (moduli panel) r)) ∧
    ∀ a : ZMod 5, ProjectiveSieve.key (transform5 panel (raw5 panel p)) ≠
      ProjectiveSieve.key (transform5 panel (raw5 panel r)+a • transform5 panel (ProjectiveSieve.errorColumn (moduli panel) r)) := by
  obtain ⟨i,limit,base⟩ := listedP
  obtain ⟨non,normal,extra⟩ := verified_columns limit (by simpa only [base] using lo)
  simp only [ordinaryCode,base] at non normal extra
  rw [transform_actual]
  refine ⟨vector_ne_zero panel rfl non,?_⟩
  by_cases present : ∃ j, moduli panel j=r
  · obtain ⟨j,rfl⟩ := present
    rw [transform_error_row panel unique_rows j,transform_actual]
    have hbound : j.val<55 := j.isLt
    constructor
    · apply key_ne_of_code_ne panel rfl
      have found := extra (j.val*6+(⟨5,by decide⟩:Fin 6).val) (by change j.val*6+5<330; omega)
      rw [extra_at j ⟨5,by decide⟩,if_pos rfl] at found
      exact found
    · intro a
      rw [←vector_affine]
      apply key_ne_of_code_ne panel rfl
      let A : Fin 6 := ⟨a.val,(ZMod.val_lt a).trans (by decide : 5<6)⟩
      have hA : A.val≠5 := by exact (ZMod.val_lt a).ne
      simpa only [extra_at j A,if_neg hA] using extra (j.val*6+A.val) (by omega)
  · have absent : ∀ j, moduli panel j≠r := fun j h => present ⟨j,h⟩
    rw [transform_error_absent panel r absent,transform_actual]
    refine ⟨key_ne_zero panel rfl non,?_⟩
    intro a
    rw [smul_zero,add_zero]
    obtain ⟨j,bound,e⟩ := listedR
    exact key_ne_of_code_ne panel rfl (by simpa only [e] using normal j bound (by simpa only [e] using less))

end Erdos889.HighPanel.B23087E5
#print axioms Erdos889.HighPanel.B23087E5.field_comparisons
