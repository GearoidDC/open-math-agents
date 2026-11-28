import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! A uniform bound on the first missing prime in the remaining search. -/

namespace Erdos889.MissingPrimeCap

private theorem power_lt_primorial : (2 : ℕ)^650917 < primorial 690000 := by
  have h := Chebyshev.theta_ge 690000
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 690001 ≤ 20 * Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^20) := Real.log_le_log (by norm_num) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog' : Real.log 690000 ≤ 20 * Real.log 2 :=
    (Real.log_le_log (by norm_num) (by norm_num : (690000:ℝ) ≤ 690001)).trans hlog
  have hs : Real.sqrt 690000 ≤ 831 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have he : 2 * Real.sqrt 690000 * Real.log 690000 ≤ (2 * 831) * (20 * Real.log 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hlog'
      (Real.log_nonneg (by norm_num)) (by norm_num)
  change (690000:ℝ)*Real.log 2 - Real.log (690000+1) -
    2*Real.sqrt 690000*Real.log 690000 ≤ Real.log (primorial 690000 : ℝ) at h
  norm_num1 at h
  have strict : 650917 * Real.log 2 < Real.log (primorial 690000 : ℝ) := by
    linarith only [h, he, hp, hlog]
  have r : ((2:ℝ)^650917) < (primorial 690000 : ℝ) := by
    apply (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos 690000)).mp
    rw [Real.log_pow]
    exact strict
  exact_mod_cast r

/-- A positive integer under the binary cutoff has a least missing prime at most 690,000. -/
theorem first_missing {n : ℕ} (pos : 0<n) (upper : n<2^650917) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 690000 ∧ ¬p∣n ∧ ∀ q : ℕ, q.Prime → q<p → q∣n := by
  classical
  have somePrime : ∃ p : ℕ, p.Prime ∧ p ≤ 690000 ∧ ¬p∣n := by
    by_contra! none
    have sub : Nat.primesLE 690000 ⊆ n.primeFactors := by
      intro p mem
      obtain ⟨le, pp⟩ := Nat.mem_primesLE.mp mem
      exact Nat.mem_primeFactors.mpr ⟨pp, none p pp le, pos.ne'⟩
    have div : primorial 690000 ∣ n := by
      rw [primorial_eq_prod_primesLE]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n)
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos div)) (upper.trans power_lt_primorial)
  obtain ⟨pp, small, miss⟩ := Nat.find_spec somePrime
  refine ⟨Nat.find somePrime, pp, small, miss, ?_⟩
  intro q pq lt
  by_contra notDvd
  exact Nat.find_min somePrime lt ⟨pq, lt.le.trans small, notDvd⟩

end Erdos889.MissingPrimeCap

#print axioms Erdos889.MissingPrimeCap.first_missing
