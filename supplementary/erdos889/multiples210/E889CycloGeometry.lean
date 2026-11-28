import E889TwelfthGap
import Mathlib.Data.Finset.Powerset

/-! Each factor of a cubic sum of fourth powers lies between consecutive
squares. Factorizations with restricted prime support have a squarefree part. -/
namespace Erdos889.CycloGeometry
open Finset
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

def factor (second : Bool) (w : ℕ) : ℕ := if second then w^2+w+1 else w+2

def value (second : Bool) (q i : ℕ) : ℕ :=
  factor second ((i^4%q+q-1)%q) % q

theorem reduced (second : Bool) {q z w : ℕ} (qp : 0<q) (hw : w+1=z^4) :
    Nat.ModEq q (value second q (z%q)) (factor second w) := by
  let i := z%q
  let a := i^4%q+q-1
  have h : Nat.ModEq q (a%q) w := by
    apply Nat.ModEq.add_right_cancel' 1
    have t : a+1=i^4%q+q := by dsimp only [a]; omega
    have f := ((Nat.mod_modEq a q).add_right 1)
    rw [t] at f
    rw [hw]
    exact f.trans ((show Nat.ModEq q (i^4%q+q) (i^4%q) from Nat.add_mod_right ..).trans
      ((Nat.mod_modEq (i^4) q).trans ((Nat.mod_modEq z q).pow 4)))
  unfold value
  refine (Nat.mod_modEq _ q).trans ?_
  change Nat.ModEq q (factor second (a%q)) (factor second w)
  cases second
  · exact h.add_right 2
  · exact ((h.pow 2).add h).add_right 1

theorem no_square {z w : ℕ} (large : 1<z) (hw : w+1=z^4) (second : Bool) (y : ℕ) :
    factor second w≠y^2 := by
  have zz : 16≤z^4 := Nat.pow_le_pow_left large 4
  have wp : 0<w := by omega
  cases second
  · change w+2≠y^2
    intro h
    have e : w+2=(z^2)^2+1 := by rw [show (z^2)^2=z^4 by ring]; omega
    by_cases small : y≤z^2
    · have := Nat.pow_le_pow_left small 2
      omega
    · have := Nat.pow_le_pow_left (show z^2+1≤y by omega) 2
      nlinarith only [h,e,this,large]
  · change w^2+w+1≠y^2
    intro h
    by_cases small : y≤w
    · have := Nat.pow_le_pow_left small 2
      omega
    · have := Nat.pow_le_pow_left (show w+1≤y by omega) 2
      nlinarith only [h,this,wp]

theorem squarefree_part {s : Finset ℕ} (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p∈s) :
    ∃ t ∈ s.powerset, ∃ y : ℕ, m=(∏ p ∈ t, p)*y^2 := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),1,by simp⟩
  | prime_mul p n pp ih =>
    obtain ⟨t,sub,y,h⟩ := ih (Nat.pos_of_mul_pos_left pos)
      (fun q pq d => sup q pq (dvd_mul_of_dvd_right d _))
    have ht := Finset.mem_powerset.mp sub
    have ps := sup p pp (dvd_mul_right p n)
    by_cases inT : p∈t
    · refine ⟨t.erase p,Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset ..) ht),p*y,?_⟩
      have mult := Finset.mul_prod_erase t (fun x : ℕ => x) inT
      rw [h,←mult]
      ring
    · refine ⟨insert p t,Finset.mem_powerset.mpr (Finset.insert_subset ps ht),y,?_⟩
      rw [h,Finset.prod_insert inT]
      ring

end Erdos889.CycloGeometry
#print axioms Erdos889.CycloGeometry.squarefree_part
