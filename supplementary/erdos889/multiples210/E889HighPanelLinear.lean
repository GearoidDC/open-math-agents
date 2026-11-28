import E889HighPanelPacking
import E889HighPanelNormalization
import Mathlib.Algebra.BigOperators.Fin

/-! The packed integer projection represents the matrix acting on the
character rows over the field of five elements. -/
namespace Erdos889.HighPanel

def moduli (p : Panel) (j : Fin p.rows.size) := p.rows[j].q
def raw5 (p : Panel) (b : ℕ) (j : Fin p.rows.size) : ZMod 5 := logAt p p.rows[j] b

def transform5 (p : Panel) : (Fin p.rows.size → ZMod 5) →ₗ[ZMod 5] (Fin p.dimensions → ZMod 5) where
  toFun v i := ∑ j, (weight p p.rows[j] i.val : ZMod 5)*v j
  map_add' u v := by funext i; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]; congr 1; ext; ring

theorem dot_sum (p : Panel) (b i : ℕ) :
    naturalDot p b i = ∑ j : Fin p.rows.size, weight p p.rows[j] i * logAt p p.rows[j] b := by
  unfold naturalDot
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem transform_eq_vector (p : Panel) (b : ℕ)
    (lanes : ∀ i : Fin p.dimensions, digit p.laneWidth (projected p b) i.val = naturalDot p b i.val) :
    transform5 p (raw5 p b) = vector5 p (projected p b) := by
  funext i
  change (∑ j : Fin p.rows.size, (weight p p.rows[j] i.val : ZMod 5) * (logAt p p.rows[j] b : ZMod 5)) = _
  rw [vector5,lanes,dot_sum,Nat.cast_sum]
  simp only [Nat.cast_mul]

theorem transform_error_row (p : Panel) (unique : Function.Injective (moduli p)) (j : Fin p.rows.size) :
    transform5 p (ProjectiveSieve.errorColumn (K:=ZMod 5) (moduli p) (moduli p j)) = vector5 p p.rows[j].weights := by
  funext i
  change (∑ k : Fin p.rows.size, (weight p p.rows[k] i.val : ZMod 5) * (if moduli p k=moduli p j then 1 else 0)) = _
  simp only [unique.eq_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem transform_error_absent (p : Panel) (r : ℕ) (absent : ∀ j, moduli p j≠r) :
    transform5 p (ProjectiveSieve.errorColumn (K:=ZMod 5) (moduli p) r) = 0 := by
  have eq : ProjectiveSieve.errorColumn (K:=ZMod 5) (moduli p) r = 0 := by
    funext j
    simp [ProjectiveSieve.errorColumn,absent j]
  rw [eq,map_zero]

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.transform_eq_vector
