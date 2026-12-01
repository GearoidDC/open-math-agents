import OMAReductions.R_oeis_a400171_R2
import Mathlib.NumberTheory.Bertrand

namespace A400171Sparse
open OMA.S_oeis_a400171

/-- Among admissible prime powers greater than one, only 2 has integral quotient. -/
theorem eligible_prime_power {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hcap : ¬ p ^ p ∣ p ^ e)
    (hd : primorialLog (p ^ e) ∣ arithmeticDerivative (p ^ e)) :
    p ^ e = 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hfac : (p ^ (b + 1)).factorization p = b + 1 := by
    simp [hp.factorization_pow]
  have hquot : p ^ (b + 1) / p = p ^ b := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp only [primorialLog, arithmeticDerivative, Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,
    Finset.sum_singleton, hfac, hquot] at hd
  have hw : primorial (p - 1) ∣ p ^ b := (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
  have hp2 : p = 2 := by
    by_contra h
    have htwo := hp.two_le
    have ht := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ p-1 by omega)
    have := Nat.prime_two.dvd_of_dvd_pow (ht.trans hw)
    exact h ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp this)
  subst p
  have hb : b = 0 := by
    by_contra h
    exact hcap (pow_dvd_pow 2 (by omega))
  simp [hb]

theorem weight_exceeds {x : ℕ} (hx : 13 ≤ x) : 3*x^2 < primorial (x-1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x ≤ 26
    · calc
        3*x^2 ≤ 3*26^2 := by gcongr
        _ < primorial 12 := by decide
        _ ≤ _ := primorial_mono (by omega)
    let m := (x-1)/2
    have hm : 13 ≤ m := by dsimp [m]; omega
    have hmx : 2*m ≤ x-1 := by dsimp [m]; omega
    have hx2 : x ≤ 2*(m+1) := by dsimp [m]; omega
    obtain ⟨p,hp,hmp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hcop := hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le.mpr hmp) (hp.dvd_primorial_iff.mp hd))
    have hd := hcop.mul_dvd_of_dvd_of_dvd
      (hp.dvd_primorial_iff.mpr (show p ≤ x-1 by omega))
      (primorial_dvd_primorial (show m ≤ x-1 by omega))
    have hi := ih (m+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi
    calc
      3*x^2 ≤ 3*(2*(m+1))^2 := by gcongr
      _ = 4*(3*(m+1)^2) := by ring
      _ < 4*primorial m := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ ≤ p*primorial m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_of_dvd (primorial_pos _) hd

theorem sparse_cutoff {k : ℕ} (hk : 1 < k) (hs : Squarefree k)
    (hc : k.primeFactors.card ≤ 3) (hd : primorialLog k ∣ arithmeticDerivative k) :
    k ∣ 2310 := by
  have hn : k.primeFactors.Nonempty :=
    ⟨k.minFac, (Nat.mem_primeFactors_of_ne_zero hs.ne_zero).mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k⟩⟩
  let q := k.primeFactors.max' hn
  have hq : q ∈ k.primeFactors := Finset.max'_mem _ _
  have hm (p) (hp : p ∈ k.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  have hprime := Nat.prime_of_mem_primeFactors hq
  have he (p) (hp : p ∈ k.primeFactors) : k.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hterm (p) (hp : p ∈ k.primeFactors) : k/p ≤ q^2 := by
    have hprod := Finset.prod_erase_mul (k.primeFactors) (fun x => x) hp
    rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
    calc
      k/p = ∏ r ∈ k.primeFactors.erase p, r := by
        conv_lhs => rw [← hprod]
        exact Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos
      _ ≤ q^(k.primeFactors.erase p).card :=
        Finset.prod_le_pow_card _ _ _ (fun r hr => hm r (Finset.mem_erase.mp hr).2)
      _ ≤ q^2 := Nat.pow_le_pow_right hprime.pos (by rw [Finset.card_erase_of_mem hp]; omega)
  have hD : arithmeticDerivative k ≤ 3*q^2 := by
    calc
      arithmeticDerivative k ≤ ∑ _p ∈ k.primeFactors, q^2 := by
        apply Finset.sum_le_sum
        intro p hp
        simpa [he p hp] using hterm p hp
      _ ≤ 3*q^2 := by simpa using Nat.mul_le_mul_right (q^2) hc
  have hpos : 0 < arithmeticDerivative k := by
    have H := Finset.single_le_sum (f := fun p => k.factorization p*(k/p))
      (fun p _ => Nat.zero_le _) hq
    have Hq := Nat.div_pos (Nat.le_of_dvd hs.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hq))
      hprime.pos
    simp only [he q hq, one_mul] at H
    exact Hq.trans_le H
  have hL : primorial (q-1) ≤ primorialLog k := by
    have H := Finset.single_le_sum (f := fun p => k.factorization p*primorial (p-1))
      (fun p _ => Nat.zero_le _) hq
    simpa [primorialLog, he q hq] using H
  have hq12 : q ≤ 12 := by
    by_contra! h
    exact (not_lt_of_ge (hL.trans ((Nat.le_of_dvd hpos hd).trans hD))) (weight_exceeds h)
  have h2310 : primorial 12 = 2310 := by decide
  rw [← h2310, ← Nat.prod_primeFactors_of_squarefree hs]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hm p hp; omega),
    Nat.prime_of_mem_primeFactors hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_check : ∀ k ∈ (2310 : ℕ).divisors, 1 < k →
    primorialLog k ∣ arithmeticDerivative k → k ∈ ({2,10,15} : Finset ℕ) ∧
    arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k := by decide +kernel

end A400171Sparse

theorem OMA.solution : OMA.R_oeis_a400171_R2.H1 := by
  intro k hk hcap hd hcase
  rcases hcase with hpow | ⟨hs,hc⟩
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    rw [A400171Sparse.eligible_prime_power hp he.ne' (hcap p hp) hd]
    decide +kernel
  · have hdiv := A400171Sparse.sparse_cutoff hk hs hc hd
    exact A400171Sparse.finite_check k (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hk hd
