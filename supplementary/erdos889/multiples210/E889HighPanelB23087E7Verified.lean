import E889BandClosure
import E889HighPanelArithmetic
import E889HighPanelB23087E5PrimeCoverage
import E889HighPanelB23087E7Ordinary
import E889HighPanelB23087E7Sorted
import E889HighPanelB23087E7Erasure
import E889HighPanelB23087E7InputsFixed
import E889HighPanelB23087E7InputsCharacters
import Mathlib.NumberTheory.PrimeCounting

/-! A verified order-7 panel using the shared lower-band prime index. -/
namespace Erdos889.HighPanel.B23087E7
set_option maxRecDepth 65536
set_option maxHeartbeats 0

instance primeOrder : Fact (Nat.Prime 7) := ⟨by decide⟩
instance arithmeticLaws : Arithmetic.Laws 7 where
  ratio := by decide +kernel
  unit := by decide +kernel

private theorem layouts : ∀ j : Fin 52, layoutOK panel j.val=true := by decide +kernel

private theorem row_at {w : Row} (mem : w∈panel.rows) :
    ∃ j : Fin 52, panel.rows[j.val]?.getD default=w := by
  obtain ⟨j,bound,rfl⟩ := Array.mem_iff_getElem.mp mem
  exact ⟨⟨j,bound⟩,by simp [Array.getElem?_eq_getElem bound]⟩

theorem fits : FitsLayout panel := by
  intro w hw
  obtain ⟨j,rfl⟩ := row_at hw
  exact (of_decide_eq_true (layouts j)).1

theorem weight_bound {w : Row} (mem : w∈panel.rows) {j : ℕ} (hj : j<panel.dimensions) :
    weight panel w j ≤ 6 := by
  obtain ⟨i,rfl⟩ := row_at mem
  exact Nat.le_of_lt_succ ((of_decide_eq_true (layouts i)).2 ⟨j,hj⟩)

theorem log_bound {w : Row} (mem : w∈panel.rows) (b : ℕ) : logAt panel w b≤6 := by
  obtain ⟨j,rfl⟩ := row_at mem
  have obs := row_observation panel (characters_checked j.val (Nat.zero_le _) j.isLt) b
  exact Nat.le_of_lt_succ obs.2.2.2.2.1

theorem dot_bound (b : ℕ) {j : ℕ} (hj : j<panel.dimensions) : naturalDot panel b j ≤ 1872 := by
  let xs := panel.rows.toList.map fun w => weight panel w j*logAt panel w b
  have each (x : ℕ) (hx : x∈xs) : x≤36 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_le_mul (weight_bound (Array.mem_toList_iff.mp hw) hj) (log_bound (Array.mem_toList_iff.mp hw) b)
  have length : xs.length=52 := by simp only [xs,List.length_map,Array.length_toList]; rfl
  have h := List.sum_le_card_nsmul xs 36 each
  rw [length] at h
  exact h

theorem dot_lane (b : ℕ) {i : ℕ} (hi : i<panel.dimensions) :
    digit panel.laneWidth (projected panel b) i = naturalDot panel b i := by
  exact projected_lane panel fits b i (fun j hj => (dot_bound b hj).trans_lt (by decide)) hi

theorem erased_lane (b : ℕ) (a : Fin 7) {w : Row} (hw : w∈panel.rows) {i : ℕ} (hi : i<panel.dimensions) :
    digit panel.laneWidth (projected panel b+a.val*w.weights) i = naturalDot panel b i+a.val*weight panel w i := by
  apply affine_lane panel fits b i a.val w hw _ hi
  intro j hj
  have bd := Nat.add_le_add (dot_bound b hj) (Nat.mul_le_mul (Nat.le_of_lt_succ a.isLt) (weight_bound hw hj))
  exact bd.trans_lt (by decide)
theorem verified_columns {i : ℕ} (lim : i<2543) (lo : 6500<panel.bases.get i) :
    ordinaryCode panel i≠0 ∧
      (∀ j, j<2543 → panel.bases.get j<panel.bases.get i → ordinaryCode panel i≠ordinaryCode panel j) ∧
      (∀ j, j<416 → ordinaryCode panel i≠extraCode panel j) := by
  have inj := dictionary_injective panel (fun j h => sorted_checked j (Nat.zero_le _) (by
    change j+1<2907 at h
    omega))
  have check_i := ordinary_checked i (Nat.zero_le _) lim
  have high : panel.low<panel.bases.get i := lo
  refine ⟨ordinary_nonzero panel check_i high,?_,?_⟩
  · intro j lj lt
    exact ordinary_separates panel inj check_i (ordinary_checked j (Nat.zero_le _) lj) high lt
  · intro j lj
    have rows : ∀ a : Fin 416, extraBase panel a.val≤6500 := by decide +kernel
    apply extra_separates panel inj check_i (erasure_checked j (Nat.zero_le _) lj) high
    exact (rows ⟨j,lj⟩).trans_lt lo
theorem transform_actual (b : ℕ) : Arithmetic.transform 7 panel (Arithmetic.raw 7 panel b)=Arithmetic.vector 7 panel (projected panel b) :=
  Arithmetic.to_vector 7 panel b (fun i => dot_lane b i.isLt)

theorem transforms_fixed {b : ℕ} (mem : b∈Nat.primesLE 151) : Arithmetic.transform 7 panel (Arithmetic.raw 7 panel b)=0 := by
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

private theorem extra_at (j : Fin panel.rows.size) (a : Fin 8) :
    extraCode panel (j.val*8+a.val)=code panel (if a.val=7 then panel.rows[j].weights
      else projected panel (moduli panel j)+a.val*panel.rows[j].weights) := by
  unfold extraCode
  change code panel (if (j.val*8+a.val)%8=7 then (panel.rows[(j.val*8+a.val)/8]?.getD default).weights
    else projected panel (panel.rows[(j.val*8+a.val)/8]?.getD default).q +
      ((j.val*8+a.val)%8)*(panel.rows[(j.val*8+a.val)/8]?.getD default).weights) = _
  have div : (j.val*8+a.val)/8=j.val := by omega
  have rem : (j.val*8+a.val)%8=a.val := by omega
  simp only [div,rem,Array.getElem?_eq_getElem j.isLt,Option.getD_some,moduli]
  rfl

private theorem vector_affine (j : Fin panel.rows.size) (a : ZMod 7) :
    Arithmetic.vector 7 panel (projected panel (moduli panel j)+a.val*panel.rows[j].weights)=
      Arithmetic.vector 7 panel (projected panel (moduli panel j))+a • Arithmetic.vector 7 panel panel.rows[j].weights := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Arithmetic.vector]
  have e := erased_lane (moduli panel j) ⟨a.val,ZMod.val_lt a⟩ (w:=panel.rows[j]) (Array.getElem_mem j.isLt) i.isLt
  change digit panel.laneWidth (projected panel (moduli panel j)+a.val*panel.rows[j].weights) i.val =
    naturalDot panel (moduli panel j) i.val + a.val * weight panel panel.rows[j] i.val at e
  rw [e,dot_lane (moduli panel j) i.isLt]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,weight]

theorem field_comparisons {p r : ℕ} (listedP : ∃ i, i<2543 ∧ panel.bases.get i=p)
    (listedR : ∃ j, j<2543 ∧ panel.bases.get j=r) (lo : 6500<p) (less : r<p) :
    Arithmetic.transform 7 panel (Arithmetic.raw 7 panel p) ≠ 0 ∧
    ProjectiveSieve.key (Arithmetic.transform 7 panel (Arithmetic.raw 7 panel p)) ≠
      ProjectiveSieve.key (Arithmetic.transform 7 panel (ProjectiveSieve.errorColumn (moduli panel) r)) ∧
    ∀ a : ZMod 7, ProjectiveSieve.key (Arithmetic.transform 7 panel (Arithmetic.raw 7 panel p)) ≠
      ProjectiveSieve.key (Arithmetic.transform 7 panel (Arithmetic.raw 7 panel r)+a • Arithmetic.transform 7 panel (ProjectiveSieve.errorColumn (moduli panel) r)) := by
  obtain ⟨i,limit,base⟩ := listedP
  obtain ⟨non,normal,extra⟩ := verified_columns limit (by simpa only [base] using lo)
  simp only [ordinaryCode,base] at non normal extra
  rw [transform_actual]
  refine ⟨Arithmetic.nonzero (ell:=7) panel rfl non,?_⟩
  by_cases present : ∃ j, moduli panel j=r
  · obtain ⟨j,rfl⟩ := present
    rw [Arithmetic.error_row 7 panel unique_rows j,transform_actual]
    have hbound : j.val<52 := j.isLt
    constructor
    · apply Arithmetic.different (ell:=7) panel rfl
      have found := extra (j.val*8+(⟨7,by decide⟩:Fin 8).val) (by change j.val*8+7<416; omega)
      rw [extra_at j ⟨7,by decide⟩,if_pos rfl] at found
      exact found
    · intro a
      rw [←vector_affine]
      apply Arithmetic.different (ell:=7) panel rfl
      let A : Fin 8 := ⟨a.val,(ZMod.val_lt a).trans (by decide : 7<8)⟩
      have hA : A.val≠7 := by exact (ZMod.val_lt a).ne
      simpa only [extra_at j A,if_neg hA] using extra (j.val*8+A.val) (by omega)
  · have absent : ∀ j, moduli panel j≠r := fun j h => present ⟨j,h⟩
    rw [Arithmetic.error_absent 7 panel r absent,transform_actual]
    refine ⟨Arithmetic.key_nonzero (ell:=7) panel rfl non,?_⟩
    intro a
    rw [smul_zero,add_zero]
    obtain ⟨j,bound,e⟩ := listedR
    exact Arithmetic.different (ell:=7) panel rfl (by simpa only [e] using normal j bound (by simpa only [e] using less))
private theorem row_character (i : Fin panel.rows.size) (b : ℕ) :
    let w := panel.rows[i]
    w.q.Prime ∧ w.q≤panel.low ∧ ((w.root : ZMod w.q)^panel.order=1) ∧ (w.root : ZMod w.q)≠1 ∧
    logAt panel w b<panel.order ∧ (¬w.q∣b → (b : ZMod w.q)^((w.q-1)/panel.order)=(w.root : ZMod w.q)^(logAt panel w b)) := by
  let verified (w : Row) := w.q.Prime ∧ w.q≤panel.low ∧ ((w.root : ZMod w.q)^panel.order=1) ∧ (w.root : ZMod w.q)≠1 ∧
    logAt panel w b<panel.order ∧ (¬w.q∣b → (b : ZMod w.q)^((w.q-1)/panel.order)=(w.root : ZMod w.q)^(logAt panel w b))
  have original : verified (panel.rows[i.val]?.getD default) :=
    row_observation panel (characters_checked i.val (Nat.zero_le _) i.isLt) b
  have same : panel.rows[i.val]?.getD default=panel.rows[i] := by simp
  exact (congrArg verified same).mp original

def verifiedPanel : ProjectiveSieve.Panel 7 151 6500 23087 where
  m := panel.rows.size
  d := panel.dimensions
  q := moduli panel
  inj := unique_rows
  c i b := logAt panel panel.rows[i] b
  t i := (panel.rows[i].q-1)/7
  z i := panel.rows[i].root
  T := Arithmetic.transform 7 panel
  row_bounds i := by
    have row := row_character i 1
    have lower : ∀ j : Fin panel.rows.size, 151 < moduli panel j := by decide +kernel
    exact ⟨row.1,lower i,row.2.1⟩
  order i := ⟨(row_character i 1).2.2.1,(row_character i 1).2.2.2.1⟩
  character i b prime _ ne := (row_character i b).2.2.2.2.2 (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (row_character i b).1 prime).mp dv).symm)
  fixed := fun _ mem => transforms_fixed mem
  separates := fun p r pp lo hi rp cut less => field_comparisons
    (B23087E5.all_primes p (by omega) (by omega) pp) (B23087E5.all_primes r cut (by omega) rp) lo less

theorem divides {n p k : ℕ} (sol : v_l 1 n=1) (pp : p.Prime) (lo : 6500<p)
    (hi : p≤23087) (kp : 0<k) (kl : k<p) (hit : p∣n+k) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) :
    7 ∣ (n+k).factorization p :=
  Arithmetic.lower_divisibility verifiedPanel sol pp lo hi kp kl hit prior
end Erdos889.HighPanel.B23087E7
#print axioms Erdos889.HighPanel.B23087E7.verifiedPanel
#print axioms Erdos889.HighPanel.B23087E7.divides
