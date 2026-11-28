import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fin.Basic

/-! Arithmetic of bounded triangular congruences. -/
namespace Erdos889.TriangularStep

theorem reject {h m A e t : ℕ}
    (actual : Nat.ModEq (h*m) (A+h*e) t) (bad : ¬Nat.ModEq h A t) : False := by
  have zero : Nat.ModEq h (h*e) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right h e)
  have shift : Nat.ModEq h (A+h*e) A := by simpa only [add_zero] using zero.add_left A
  exact bad (shift.symm.trans (actual.of_dvd (dvd_mul_right h m)))

def remainder (m A t : ℕ) := (t%m+m-A%m)%m

theorem remainder_spec {m : ℕ} (pos : 0 < m) (A t : ℕ) : Nat.ModEq m (A+remainder m A t) t := by
  have le := Nat.mod_lt A pos
  have eq : A%m+(t%m+m-A%m)=t%m+m := by omega
  have reduce : Nat.ModEq m (A+remainder m A t) (A%m+(t%m+m-A%m)) :=
    (Nat.mod_modEq A m).symm.add (Nat.mod_modEq _ _)
  rw [eq] at reduce
  exact reduce.trans (by simp [Nat.ModEq])

theorem residue {m A e t : ℕ} (hm : 0 < m) (eq : Nat.ModEq m (A+e) t) : e%m=remainder m A t := by
  have h := Nat.ModEq.add_left_cancel' A (eq.trans (remainder_spec hm A t).symm)
  exact h.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hm))

/-- Given a checked residue r, testing these bounded multiples of m covers
the whole exponent coordinate regardless of the lattice algorithm used. -/
theorem enumerate {h m A e t r B : ℕ} {P : ℕ → Prop} (scale : 0 < h)
    (actual : Nat.ModEq (h*m) (A+h*e) t) (witness : Nat.ModEq (h*m) (A+h*r) t)
    (small : r < m) (positive : 0 < e) (cap : e≤B)
    (children : ∀ i : Fin (B/m+1), 0 < r+m*i.val → r+m*i.val≤B → P (r+m*i.val)) : P e := by
  have eq := Nat.ModEq.mul_left_cancel' scale.ne' (Nat.ModEq.add_left_cancel' A (actual.trans witness.symm))
  have rm : e%m=r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt small] using eq
  let i : Fin (B/m+1) := ⟨e/m,Nat.lt_succ_of_le (Nat.div_le_div_right cap)⟩
  have value : r+m*i.val=e := by simpa only [i,← rm] using Nat.mod_add_div e m
  simpa only [value] using children i (value.symm ▸ positive) (value.symm ▸ cap)

end Erdos889.TriangularStep
#print axioms Erdos889.TriangularStep.enumerate
