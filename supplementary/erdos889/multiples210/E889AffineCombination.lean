import E889AffineCharacter
import Mathlib.Algebra.BigOperators.ModEq

/-! Combine affine logarithm rows, including rows of different orders,
into a single necessary congruence in a proposed certificate. -/
namespace Erdos889.AffineCharacter
open Finset

theorem combine {ι : Type*} (rows : Finset ι) (bases : Finset ℕ)
    (c : ι → ℕ → ℕ) (e : ℕ → ℕ) (rhs m w : ι → ℕ) (M : ℕ)
    (h : ∀ i ∈ rows, Nat.ModEq (m i) (∑ b ∈ bases, c i b * e b) (rhs i))
    (div : ∀ i ∈ rows, M ∣ w i * m i) :
    Nat.ModEq M (∑ b ∈ bases, (∑ i ∈ rows, w i * c i b) * e b)
      (∑ i ∈ rows, w i * rhs i) := by
  have sumRow := Nat.ModEq.sum (s:=rows) (fun i hi => ((h i hi).mul_left' (w i)).of_dvd (div i hi))
  calc
    _ = ∑ b ∈ bases, ∑ i ∈ rows, (w i * c i b) * e b := by simp only [sum_mul]
    _ = ∑ i ∈ rows, ∑ b ∈ bases, (w i * c i b) * e b := sum_comm
    _ = ∑ i ∈ rows, w i * ∑ b ∈ bases, c i b * e b := by simp only [mul_sum,Nat.mul_assoc]
    _ ≡ _ [MOD M] := sumRow

/-- A combination killing every exponent cannot have a nonzero target. -/
theorem inconsistent {M rhs : ℕ} (s : Finset ℕ) (a e : ℕ → ℕ)
    (row : Nat.ModEq M (∑ b ∈ s, a b * e b) rhs)
    (zero : ∀ b ∈ s, Nat.ModEq M (a b) 0) (bad : ¬Nat.ModEq M rhs 0) : False := by
  apply bad
  exact row.symm.trans (Nat.ModEq.sum_zero fun b hb => by
    simpa only [zero_mul] using (zero b hb).mul_right (e b))

/-- A combination isolating a positive exponent cannot require its
smallest positive residue to exceed the proven exponent cap. -/
theorem beyond_cap {M rhs r cap : ℕ} (s : Finset ℕ) (a e : ℕ → ℕ)
    (mem : r ∈ s) (pos : 0<e r) (upper : e r ≤ cap)
    (row : Nat.ModEq M (∑ b ∈ s, a b * e b) rhs)
    (unit : ∀ b ∈ s, Nat.ModEq M (a b) (if b=r then 1 else 0))
    (bad : cap < rhs%M ∨ (rhs%M=0 ∧ cap<M)) : False := by
  have h := Nat.ModEq.sum (s:=s) (fun b hb => (unit b hb).mul_right (e b))
  have isolated : Nat.ModEq M (∑ b ∈ s, a b * e b) (e r) := by
    simpa [ite_mul,mem] using h
  have eq : e r % M = rhs % M := isolated.symm.trans row
  rcases bad with large|⟨z,lt⟩
  · rw [← eq] at large
    exact (Nat.not_lt_of_ge ((Nat.mod_le _ _).trans upper)) large
  · rw [Nat.mod_eq_of_lt (upper.trans_lt lt),z] at eq
    exact pos.ne' eq

end Erdos889.AffineCharacter
#print axioms Erdos889.AffineCharacter.combine
#print axioms Erdos889.AffineCharacter.inconsistent
#print axioms Erdos889.AffineCharacter.beyond_cap
