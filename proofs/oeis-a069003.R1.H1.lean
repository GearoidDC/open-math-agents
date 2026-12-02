import OMAReductions.R_oeis_a069003_R1

namespace A069003Finite

open OMA.S_oeis_a069003

private def factorialCheck (n bound : ℕ) : Bool :=
  decide (1 < n ∧ n ≤ bound ^ 2 ∧ n.gcd (Nat.factorialBinarySplitting bound) = 1)

private theorem factorialCheck_sound {n b : ℕ} (h : factorialCheck n b = true) : n.Prime := by
  obtain ⟨hn, hs, hg⟩ := of_decide_eq_true h
  rw [← Nat.factorial_eq_factorialBinarySplitting] at hg
  have hf := (Nat.coprime_factorial_iff (m := n) (n := b) (by omega)).mp hg
  by_contra hc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  nlinarith [Nat.mul_self_lt_mul_self hf]

private def primeCheck (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime
  else if n ≤ 4096 then factorialCheck n 64 else factorialCheck n 4096

private theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · split at h <;> exact factorialCheck_sound h

/- Each row gives a displacement whose squared distance is prime. The bound
   on its square also bounds the least admissible displacement. -/
private def row (n d : ℕ) : Bool :=
  primeCheck (n^2 + d^2) && decide (d^2 ≤ 16 * (n+1))

private def Good (n : ℕ) : Prop :=
  (∃ d : ℕ, (n^2 + d^2).Prime) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) + 1)

private theorem row_sound {n d : ℕ} (h : row n d = true) : Good n := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := primeCheck_sound h.1
  have hmin : a n ≤ d := Nat.sInf_le (s := {k : ℕ | (n^2+k^2).Prime}) hp
  have hs : (d : ℝ)^2 ≤ 16 * ((n : ℝ) + 1) := by exact_mod_cast h.2
  refine ⟨⟨d, hp⟩, (by exact_mod_cast hmin : (a n : ℝ) ≤ d) |>.trans ?_⟩
  have hr := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hn := Real.sqrt_nonneg ((n : ℝ) + 1)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith


private def rows : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs => row n q && rows (n+1) qs

private theorem covers {lo : ℕ} {qs : List ℕ} (h : rows lo qs = true) :
    ∀ n, lo ≤ n → n < lo + qs.length → Good n := by
  induction qs generalizing lo with
  | nil =>
    intro n hlo hhi
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons q qs ih =>
    simp only [rows, Bool.and_eq_true] at h
    intro n hlo hhi
    by_cases hn : n = lo
    · subst n
      exact row_sound h.1
    · apply ih h.2 n (by omega)
      simp only [List.length_cons] at hhi
      omega



private theorem block1 : ∀ n, 1 ≤ n → n < 97 → Good n :=
  covers (qs := [1, 1, 2, 1, 2, 1, 2, 3, 4, 1, 4, 7, 2, 1, 2, 1, 2, 5, 6, 1, 4, 5, 8, 1, 4, 1, 2, 5, 4, 11, 4, 3, 2, 5, 2, 1, 2, 3, 10, 1, 4, 5, 8, 9, 2, 5, 2, 13, 4, 7, 4, 3, 10, 1, 4, 1, 2, 3, 6, 13, 10, 3, 32, 9, 2, 1, 2, 5, 10, 3, 6, 5, 2, 1, 4, 5, 10, 7, 4, 7, 4, 3, 18, 1, 2, 9, 2, 3, 4, 1, 4, 7, 8, 1, 2, 5]) (by decide +kernel)

private theorem block97 : ∀ n, 97 ≤ n → n < 193 → Good n :=
  covers (qs := [2, 3, 4, 3, 10, 5, 2, 11, 26, 5, 10, 5, 4, 1, 10, 3, 18, 35, 2, 1, 2, 3, 4, 1, 4, 13, 8, 1, 2, 1, 8, 7, 4, 1, 16, 5, 10, 1, 2, 5, 2, 5, 10, 3, 40, 3, 10, 11, 6, 1, 2, 5, 14, 1, 4, 23, 8, 5, 2, 1, 10, 5, 16, 1, 10, 7, 2, 5, 4, 5, 2, 13, 6, 1, 14, 7, 10, 19, 6, 1, 2, 17, 4, 1, 6, 5, 2, 1, 6, 25, 10, 3, 16, 3, 4, 7]) (by decide +kernel)

private theorem block193 : ∀ n, 193 ≤ n → n < 289 → Good n :=
  covers (qs := [2, 9, 16, 25, 8, 5, 16, 3, 14, 3, 2, 1, 6, 1, 2, 7, 6, 1, 4, 3, 8, 5, 2, 5, 2, 3, 4, 3, 4, 7, 18, 1, 14, 9, 8, 5, 4, 1, 4, 5, 2, 11, 2, 1, 10, 13, 10, 1, 16, 3, 2, 5, 2, 11, 12, 7, 4, 1, 14, 17, 2, 19, 2, 1, 18, 13, 10, 1, 20, 5, 8, 1, 2, 11, 2, 5, 10, 1, 6, 15, 20, 19, 2, 19, 2, 15, 20, 1, 4, 5, 8, 1, 14, 15, 2, 17]) (by decide +kernel)

private theorem block289 : ∀ n, 289 ≤ n → n < 385 → Good n :=
  covers (qs := [4, 9, 4, 7, 2, 5, 4, 5, 20, 3, 4, 1, 4, 5, 2, 15, 8, 1, 2, 3, 10, 7, 4, 5, 2, 1, 4, 5, 2, 5, 6, 3, 10, 25, 8, 11, 12, 1, 8, 5, 16, 7, 6, 3, 10, 5, 4, 5, 20, 5, 10, 1, 10, 5, 18, 5, 8, 9, 2, 23, 14, 1, 4, 7, 8, 25, 4, 5, 2, 3, 10, 13, 4, 13, 20, 15, 4, 5, 8, 3, 4, 7, 20, 7, 2, 5, 2, 11, 8, 13, 6, 3, 4, 3, 12, 1]) (by decide +kernel)

private theorem block385 : ∀ n, 385 ≤ n → n < 481 → Good n :=
  covers (qs := [2, 1, 20, 15, 4, 17, 4, 5, 20, 9, 4, 1, 18, 5, 16, 1, 4, 13, 2, 11, 8, 1, 2, 47, 6, 3, 4, 3, 8, 11, 14, 5, 20, 5, 14, 1, 4, 3, 2, 5, 2, 5, 2, 17, 4, 1, 6, 5, 12, 9, 2, 1, 8, 13, 4, 1, 10, 5, 28, 1, 14, 5, 2, 3, 10, 7, 4, 5, 2, 9, 2, 11, 12, 5, 40, 9, 6, 13, 2, 1, 8, 1, 12, 17, 4, 1, 10, 3, 10, 1, 2, 5, 2, 5, 14, 7]) (by decide +kernel)

private theorem block481 : ∀ n, 481 ≤ n → n < 577 → Good n :=
  covers (qs := [10, 3, 2, 5, 4, 31, 2, 13, 4, 1, 6, 25, 10, 11, 2, 1, 8, 17, 4, 7, 14, 3, 2, 5, 18, 9, 2, 7, 14, 13, 24, 3, 10, 5, 4, 5, 8, 13, 4, 17, 14, 7, 10, 11, 4, 15, 8, 5, 4, 3, 14, 13, 2, 19, 8, 1, 8, 3, 6, 7, 6, 3, 10, 1, 6, 11, 2, 17, 10, 9, 4, 5, 8, 5, 4, 1, 8, 13, 6, 11, 14, 7, 22, 19, 8, 11, 8, 3, 6, 1, 4, 3, 2, 9, 4, 1]) (by decide +kernel)

private theorem block577 : ∀ n, 577 ≤ n → n < 673 → Good n :=
  covers (qs := [2, 3, 10, 11, 10, 7, 30, 1, 4, 11, 18, 5, 16, 7, 10, 45, 2, 1, 4, 9, 10, 3, 10, 7, 4, 5, 28, 11, 2, 5, 2, 3, 4, 7, 6, 13, 2, 5, 2, 15, 8, 5, 10, 9, 4, 15, 2, 5, 14, 15, 32, 3, 4, 23, 10, 3, 8, 1, 4, 1, 10, 23, 4, 3, 26, 5, 20, 1, 8, 1, 10, 5, 14, 7, 50, 13, 12, 1, 16, 19, 28, 5, 4, 7, 6, 3, 2, 15, 2, 19, 2, 7, 14, 19, 4, 5]) (by decide +kernel)

private theorem block673 : ∀ n, 673 ≤ n → n < 769 → Good n :=
  covers (qs := [10, 1, 16, 5, 2, 37, 16, 1, 10, 3, 8, 5, 2, 1, 20, 3, 4, 1, 4, 7, 10, 15, 6, 1, 10, 3, 4, 1, 4, 7, 2, 1, 4, 5, 2, 25, 6, 7, 4, 7, 2, 1, 6, 1, 2, 13, 4, 11, 20, 5, 10, 5, 4, 25, 10, 15, 4, 7, 16, 5, 22, 11, 26, 5, 8, 13, 4, 1, 4, 13, 2, 5, 2, 15, 10, 3, 10, 1, 4, 7, 2, 5, 2, 11, 38, 13, 26, 1, 20, 7, 2, 1, 8, 9, 2, 7]) (by decide +kernel)

private theorem block769 : ∀ n, 769 ≤ n → n < 865 → Good n :=
  covers (qs := [4, 19, 4, 5, 8, 25, 4, 5, 8, 5, 4, 1, 6, 5, 8, 1, 2, 11, 2, 13, 10, 7, 4, 13, 8, 19, 2, 25, 10, 5, 6, 3, 10, 3, 10, 11, 2, 5, 20, 7, 26, 11, 44, 3, 2, 19, 8, 1, 8, 3, 4, 11, 4, 17, 2, 21, 16, 1, 2, 5, 6, 11, 10, 5, 10, 5, 6, 9, 2, 5, 6, 13, 24, 5, 8, 9, 2, 41, 2, 7, 10, 3, 20, 5, 2, 25, 4, 5, 10, 37, 4, 1, 4, 5, 8, 1]) (by decide +kernel)

private theorem block865 : ∀ n, 865 ≤ n → n < 961 → Good n :=
  covers (qs := [16, 9, 8, 27, 14, 23, 10, 7, 20, 5, 16, 41, 12, 5, 4, 23, 4, 17, 2, 5, 14, 15, 8, 5, 10, 1, 10, 7, 10, 29, 6, 15, 2, 7, 4, 7, 14, 3, 2, 11, 2, 1, 8, 5, 10, 1, 14, 5, 8, 5, 32, 21, 10, 23, 14, 1, 44, 3, 18, 29, 4, 25, 8, 13, 40, 1, 4, 13, 10, 5, 2, 1, 12, 15, 14, 11, 4, 13, 8, 5, 2, 1, 12, 7, 10, 1, 20, 3, 2, 5, 6, 15, 10, 3, 10, 1]) (by decide +kernel)

private theorem block961 : ∀ n, 961 ≤ n → n < 1057 → Good n :=
  covers (qs := [24, 5, 2, 11, 4, 1, 2, 3, 10, 7, 4, 7, 2, 11, 8, 9, 18, 25, 10, 11, 10, 3, 2, 11, 6, 1, 10, 7, 6, 7, 4, 17, 2, 5, 12, 29, 2, 13, 4, 9, 4, 7, 12, 1, 22, 15, 8, 5, 4, 1, 4, 13, 12, 5, 4, 11, 8, 5, 16, 7, 26, 5, 28, 5, 12, 11, 2, 3, 26, 7, 4, 7, 20, 19, 2, 1, 8, 5, 10, 9, 26, 7, 30, 5, 4, 11, 20, 3, 24, 13, 14, 17, 10, 1, 2, 19]) (by decide +kernel)

private theorem block1057 : ∀ n, 1057 ≤ n → n < 1153 → Good n :=
  covers (qs := [2, 5, 16, 1, 26, 23, 18, 9, 4, 1, 10, 17, 4, 1, 10, 3, 2, 11, 2, 21, 8, 3, 16, 1, 14, 23, 2, 19, 16, 5, 2, 3, 14, 7, 10, 17, 30, 1, 8, 1, 10, 5, 16, 7, 10, 3, 20, 19, 2, 1, 20, 7, 4, 11, 14, 3, 8, 9, 12, 19, 2, 15, 4, 17, 14, 13, 2, 1, 26, 9, 8, 5, 20, 7, 4, 3, 8, 5, 14, 19, 20, 5, 4, 1, 16, 15, 20, 1, 2, 1, 8, 5, 10, 1, 6, 37]) (by decide +kernel)

private theorem block1153 : ∀ n, 1153 ≤ n → n < 1249 → Good n :=
  covers (qs := [10, 19, 46, 1, 2, 23, 6, 7, 4, 15, 10, 31, 18, 5, 8, 27, 4, 11, 20, 17, 100, 1, 2, 1, 2, 7, 16, 7, 4, 35, 2, 1, 2, 9, 8, 5, 24, 3, 10, 17, 30, 5, 2, 5, 2, 5, 14, 31, 6, 13, 2, 15, 12, 5, 22, 23, 4, 1, 6, 5, 8, 15, 34, 11, 8, 5, 26, 9, 10, 3, 10, 25, 12, 21, 20, 3, 6, 11, 4, 5, 20, 9, 2, 25, 2, 7, 4, 9, 16, 5, 20, 1, 14, 1, 2, 25]) (by decide +kernel)

private theorem block1249 : ∀ n, 1249 ≤ n → n < 1345 → Good n :=
  covers (qs := [6, 27, 4, 3, 8, 25, 2, 5, 2, 3, 20, 19, 4, 3, 2, 5, 4, 29, 10, 3, 4, 13, 6, 7, 10, 1, 2, 1, 10, 17, 30, 13, 16, 13, 8, 55, 2, 11, 28, 15, 6, 1, 10, 5, 32, 1, 8, 5, 22, 5, 16, 3, 6, 17, 8, 5, 4, 1, 18, 17, 4, 3, 34, 13, 2, 1, 2, 1, 10, 17, 14, 1, 4, 43, 32, 1, 2, 5, 10, 17, 34, 13, 26, 47, 8, 11, 4, 9, 2, 7, 6, 1, 40, 3, 18, 5]) (by decide +kernel)

private theorem block1345 : ∀ n, 1345 ≤ n → n < 1441 → Good n :=
  covers (qs := [2, 11, 2, 13, 20, 1, 4, 5, 2, 1, 4, 5, 8, 5, 20, 3, 36, 7, 2, 15, 2, 1, 2, 5, 4, 7, 16, 5, 20, 1, 4, 1, 2, 3, 16, 11, 14, 5, 2, 5, 18, 5, 8, 5, 34, 3, 4, 7, 2, 1, 2, 11, 10, 13, 10, 3, 4, 5, 48, 5, 2, 1, 8, 13, 6, 1, 6, 15, 2, 45, 2, 1, 12, 3, 14, 1, 4, 13, 2, 5, 16, 29, 8, 13, 6, 1, 14, 15, 8, 1, 16, 11, 20, 3, 4, 1]) (by decide +kernel)

private theorem block1441 : ∀ n, 1441 ≤ n → n < 1537 → Good n :=
  covers (qs := [14, 13, 2, 9, 6, 31, 2, 3, 20, 7, 4, 13, 10, 5, 4, 1, 2, 7, 4, 1, 10, 7, 12, 11, 8, 5, 2, 37, 10, 17, 14, 7, 22, 5, 2, 19, 10, 5, 4, 9, 14, 17, 12, 11, 16, 9, 8, 5, 14, 17, 26, 5, 8, 1, 14, 19, 2, 13, 10, 37, 6, 3, 22, 1, 38, 19, 2, 5, 4, 11, 4, 5, 8, 5, 16, 11, 2, 5, 4, 7, 10, 3, 2, 1, 2, 19, 2, 3, 16, 13, 6, 5, 2, 19, 26, 25]) (by decide +kernel)

private theorem block1537 : ∀ n, 1537 ≤ n → n < 1633 → Good n :=
  covers (qs := [8, 5, 4, 3, 6, 5, 2, 9, 4, 1, 30, 7, 14, 1, 10, 5, 20, 25, 18, 1, 10, 5, 10, 7, 6, 7, 8, 1, 18, 1, 8, 3, 10, 1, 26, 7, 8, 15, 32, 1, 8, 23, 10, 1, 4, 3, 10, 19, 2, 1, 28, 5, 4, 11, 16, 15, 2, 11, 2, 31, 32, 15, 14, 7, 4, 25, 12, 11, 8, 31, 18, 13, 4, 11, 4, 3, 2, 1, 12, 1, 20, 13, 6, 29, 4, 13, 8, 11, 8, 35, 2, 5, 10, 3, 16, 23]) (by decide +kernel)

private theorem block1633 : ∀ n, 1633 ≤ n → n < 1729 → Good n :=
  covers (qs := [2, 15, 8, 9, 2, 25, 4, 1, 10, 5, 2, 1, 2, 9, 2, 3, 20, 17, 4, 3, 8, 1, 8, 5, 28, 3, 46, 1, 4, 17, 20, 1, 14, 9, 10, 37, 4, 13, 10, 3, 2, 1, 8, 1, 8, 7, 26, 13, 4, 3, 8, 1, 18, 1, 8, 17, 14, 7, 14, 35, 58, 31, 2, 11, 8, 5, 40, 1, 34, 3, 10, 11, 2, 5, 8, 5, 14, 13, 4, 5, 38, 15, 32, 1, 10, 7, 4, 9, 6, 25, 2, 9, 8, 25, 8, 23]) (by decide +kernel)

private theorem block1729 : ∀ n, 1729 ≤ n → n < 1825 → Good n :=
  covers (qs := [10, 3, 4, 3, 8, 5, 16, 1, 8, 3, 4, 13, 16, 3, 10, 21, 4, 35, 8, 3, 16, 3, 4, 5, 2, 15, 2, 1, 2, 7, 10, 7, 44, 5, 2, 5, 4, 1, 28, 3, 10, 31, 4, 3, 2, 1, 12, 5, 10, 3, 26, 7, 4, 23, 18, 1, 2, 5, 10, 37, 6, 1, 4, 5, 10, 1, 4, 11, 10, 3, 6, 13, 6, 7, 28, 5, 2, 29, 10, 17, 14, 3, 4, 7, 8, 15, 26, 1, 30, 5, 4, 17, 4, 7, 12, 1]) (by decide +kernel)

private theorem block1825 : ∀ n, 1825 ≤ n → n < 1921 → Good n :=
  covers (qs := [4, 5, 20, 5, 26, 13, 26, 7, 8, 11, 12, 19, 18, 3, 14, 3, 10, 37, 8, 5, 4, 15, 22, 17, 10, 1, 4, 23, 2, 29, 4, 9, 2, 13, 4, 1, 6, 3, 38, 15, 2, 11, 8, 13, 16, 1, 16, 17, 20, 19, 8, 1, 22, 5, 6, 7, 14, 13, 2, 1, 2, 11, 8, 3, 4, 17, 6, 25, 50, 1, 12, 25, 2, 17, 10, 9, 6, 5, 8, 19, 2, 11, 18, 13, 4, 1, 34, 3, 22, 5, 8, 15, 10, 13, 4, 1]) (by decide +kernel)

private theorem block1921 : ∀ n, 1921 ≤ n → n < 2017 → Good n :=
  covers (qs := [4, 5, 2, 35, 2, 5, 12, 5, 10, 13, 10, 5, 10, 9, 32, 51, 10, 23, 6, 1, 4, 15, 8, 5, 4, 29, 20, 5, 6, 11, 6, 7, 10, 11, 2, 19, 2, 15, 14, 9, 4, 37, 10, 1, 4, 1, 8, 13, 6, 1, 20, 15, 10, 1, 16, 9, 10, 5, 14, 1, 10, 7, 20, 15, 8, 19, 2, 27, 10, 1, 6, 7, 8, 5, 8, 21, 8, 5, 4, 9, 26, 3, 2, 5, 14, 1, 22, 7, 6, 17, 24, 17, 2, 51, 8, 25]) (by decide +kernel)

private theorem block2017 : ∀ n, 2017 ≤ n → n < 2113 → Good n :=
  covers (qs := [8, 17, 4, 3, 14, 7, 8, 9, 4, 1, 12, 17, 4, 9, 26, 3, 10, 1, 8, 21, 2, 3, 14, 11, 10, 17, 2, 29, 8, 71, 10, 5, 26, 1, 16, 35, 10, 1, 2, 1, 8, 67, 6, 7, 10, 5, 18, 1, 6, 9, 8, 35, 24, 31, 4, 13, 10, 1, 2, 11, 10, 5, 40, 1, 10, 5, 20, 1, 2, 1, 2, 17, 10, 17, 14, 7, 12, 1, 2, 1, 22, 7, 20, 11, 4, 37, 8, 15, 2, 1, 2, 5, 14, 27, 6, 7]) (by decide +kernel)

private theorem block2113 : ∀ n, 2113 ≤ n → n < 2209 → Good n :=
  covers (qs := [18, 19, 4, 1, 22, 13, 40, 1, 26, 3, 2, 19, 2, 1, 10, 15, 4, 13, 20, 3, 10, 5, 12, 1, 10, 3, 14, 3, 14, 23, 2, 29, 2, 9, 8, 23, 4, 3, 20, 37, 8, 1, 6, 9, 10, 3, 6, 11, 34, 3, 68, 11, 2, 29, 8, 5, 4, 11, 4, 13, 2, 1, 8, 15, 12, 5, 6, 3, 70, 15, 12, 5, 6, 21, 20, 13, 4, 7, 16, 5, 2, 9, 6, 19, 2, 13, 4, 7, 4, 43, 8, 21, 4, 9, 10, 5]) (by decide +kernel)

private theorem block2209 : ∀ n, 2209 ≤ n → n < 2305 → Good n :=
  covers (qs := [16, 1, 10, 13, 10, 31, 2, 5, 2, 7, 10, 19, 40, 15, 22, 1, 2, 5, 2, 5, 14, 3, 10, 13, 8, 5, 4, 25, 20, 25, 4, 11, 4, 5, 12, 19, 14, 5, 32, 7, 6, 11, 14, 13, 10, 5, 8, 5, 8, 3, 4, 1, 4, 5, 2, 15, 14, 1, 18, 5, 14, 3, 4, 3, 12, 11, 6, 11, 2, 3, 14, 7, 10, 5, 2, 5, 12, 1, 12, 17, 16, 47, 14, 13, 10, 1, 8, 19, 30, 7, 4, 7, 14, 3, 38, 1]) (by decide +kernel)

private theorem block2305 : ∀ n, 2305 ≤ n → n < 2401 → Good n :=
  covers (qs := [4, 11, 2, 5, 10, 1, 20, 7, 28, 1, 16, 11, 12, 3, 10, 1, 6, 7, 8, 29, 4, 1, 30, 43, 4, 1, 4, 3, 2, 5, 22, 1, 10, 17, 14, 11, 4, 15, 10, 5, 6, 5, 12, 5, 10, 19, 6, 23, 2, 1, 8, 25, 28, 7, 10, 1, 20, 3, 8, 5, 2, 11, 2, 13, 4, 17, 44, 3, 8, 9, 2, 71, 2, 7, 14, 1, 20, 7, 10, 5, 34, 5, 18, 5, 6, 7, 4, 5, 10, 25, 12, 9, 8, 23, 6, 11]) (by decide +kernel)

private theorem block2401 : ∀ n, 2401 ≤ n → n < 2497 → Good n :=
  covers (qs := [4, 7, 22, 1, 6, 1, 2, 5, 4, 11, 6, 13, 2, 29, 8, 5, 10, 7, 6, 1, 14, 5, 8, 19, 2, 5, 22, 7, 20, 1, 4, 45, 2, 9, 8, 5, 8, 3, 10, 11, 20, 17, 2, 5, 14, 11, 8, 23, 6, 3, 14, 3, 2, 1, 8, 1, 10, 13, 4, 1, 24, 15, 10, 1, 2, 5, 10, 17, 4, 1, 6, 17, 12, 29, 8, 11, 2, 13, 4, 3, 20, 3, 20, 29, 2, 19, 2, 3, 20, 7, 4, 15, 20, 5, 2, 1]) (by decide +kernel)

private theorem block2497 : ∀ n, 2497 ≤ n → n < 2593 → Good n :=
  covers (qs := [2, 7, 4, 3, 24, 25, 10, 5, 22, 19, 12, 7, 4, 3, 34, 3, 30, 11, 2, 1, 22, 35, 4, 19, 4, 5, 50, 31, 12, 55, 2, 13, 10, 9, 30, 5, 8, 1, 2, 1, 12, 17, 16, 3, 10, 3, 2, 25, 8, 9, 28, 5, 26, 1, 10, 3, 20, 11, 8, 29, 8, 3, 4, 13, 4, 55, 2, 9, 14, 19, 2, 23, 6, 1, 10, 7, 32, 5, 4, 1, 8, 15, 6, 7, 6, 5, 2, 29, 8, 19, 2, 17, 26, 9, 24, 5]) (by decide +kernel)

private theorem block2593 : ∀ n, 2593 ≤ n → n < 2689 → Good n :=
  covers (qs := [38, 1, 2, 9, 8, 25, 4, 1, 4, 5, 10, 1, 4, 21, 2, 7, 4, 23, 24, 13, 38, 11, 4, 55, 10, 5, 16, 7, 6, 5, 8, 1, 4, 5, 12, 35, 14, 11, 10, 25, 2, 29, 4, 5, 2, 7, 10, 49, 4, 3, 8, 5, 8, 1, 10, 3, 10, 7, 6, 23, 10, 1, 26, 5, 30, 77, 10, 43, 4, 7, 8, 1, 2, 1, 22, 17, 10, 7, 10, 13, 32, 9, 12, 1, 20, 43, 14, 37, 4, 5, 8, 1, 2, 11, 2, 13]) (by decide +kernel)

private theorem block2689 : ∀ n, 2689 ≤ n → n < 2785 → Good n :=
  covers (qs := [26, 13, 4, 13, 2, 25, 4, 5, 118, 5, 4, 1, 16, 33, 2, 11, 2, 1, 10, 15, 20, 7, 10, 17, 10, 35, 26, 29, 2, 7, 24, 13, 14, 3, 8, 19, 6, 9, 10, 13, 10, 1, 26, 7, 8, 11, 2, 1, 10, 3, 16, 7, 14, 17, 20, 9, 8, 1, 12, 5, 34, 19, 16, 13, 8, 1, 6, 5, 2, 13, 4, 1, 4, 23, 28, 5, 8, 1, 20, 3, 4, 1, 6, 5, 2, 9, 2, 1, 2, 25, 4, 1, 16, 25, 10, 25]) (by decide +kernel)

private theorem block2785 : ∀ n, 2785 ≤ n → n < 2881 → Good n :=
  covers (qs := [4, 11, 8, 3, 6, 11, 30, 3, 22, 1, 12, 29, 20, 7, 14, 9, 10, 7, 10, 1, 8, 5, 2, 7, 6, 9, 56, 3, 10, 11, 2, 9, 8, 7, 4, 17, 6, 3, 2, 1, 2, 19, 8, 33, 4, 27, 20, 5, 2, 1, 2, 1, 12, 17, 4, 7, 10, 3, 2, 35, 6, 9, 8, 13, 4, 1, 4, 3, 10, 11, 16, 11, 8, 13, 20, 19, 10, 5, 8, 1, 26, 15, 18, 13, 4, 9, 20, 25, 8, 25, 2, 1, 8, 13, 16, 13]) (by decide +kernel)

private theorem block2881 : ∀ n, 2881 ≤ n → n < 2977 → Good n :=
  covers (qs := [6, 23, 22, 1, 2, 29, 2, 7, 10, 1, 6, 5, 18, 5, 28, 1, 12, 37, 6, 1, 14, 7, 2, 31, 6, 11, 2, 3, 14, 7, 10, 5, 20, 15, 8, 1, 2, 5, 26, 3, 4, 23, 12, 1, 2, 1, 18, 5, 10, 3, 14, 5, 30, 1, 6, 5, 2, 7, 10, 11, 6, 17, 2, 1, 2, 5, 8, 3, 4, 33, 10, 13, 18, 5, 2, 15, 2, 5, 10, 1, 4, 5, 10, 1, 2, 21, 10, 5, 26, 41, 6, 3, 2, 1, 4, 41]) (by decide +kernel)

private theorem block2977 : ∀ n, 2977 ≤ n → n < 3001 → Good n :=
  covers (qs := [12, 7, 14, 13, 16, 13, 28, 11, 4, 1, 8, 5, 4, 3, 16, 5, 10, 29, 4, 11, 2, 3, 4, 7]) (by decide +kernel)

end A069003Finite

open A069003Finite in
theorem OMA.solution : OMA.R_oeis_a069003_R1.H1 := by
  intro n hlo hhi
  by_cases h1537 : n < 1537
  · by_cases h769 : n < 769
    · by_cases h385 : n < 385
      · by_cases h193 : n < 193
        · by_cases h97 : n < 97
          · exact block1 n (by omega) (by omega)
          · exact block97 n (by omega) (by omega)
        · by_cases h289 : n < 289
          · exact block193 n (by omega) (by omega)
          · exact block289 n (by omega) (by omega)
      · by_cases h577 : n < 577
        · by_cases h481 : n < 481
          · exact block385 n (by omega) (by omega)
          · exact block481 n (by omega) (by omega)
        · by_cases h673 : n < 673
          · exact block577 n (by omega) (by omega)
          · exact block673 n (by omega) (by omega)
    · by_cases h1153 : n < 1153
      · by_cases h961 : n < 961
        · by_cases h865 : n < 865
          · exact block769 n (by omega) (by omega)
          · exact block865 n (by omega) (by omega)
        · by_cases h1057 : n < 1057
          · exact block961 n (by omega) (by omega)
          · exact block1057 n (by omega) (by omega)
      · by_cases h1345 : n < 1345
        · by_cases h1249 : n < 1249
          · exact block1153 n (by omega) (by omega)
          · exact block1249 n (by omega) (by omega)
        · by_cases h1441 : n < 1441
          · exact block1345 n (by omega) (by omega)
          · exact block1441 n (by omega) (by omega)
  · by_cases h2305 : n < 2305
    · by_cases h1921 : n < 1921
      · by_cases h1729 : n < 1729
        · by_cases h1633 : n < 1633
          · exact block1537 n (by omega) (by omega)
          · exact block1633 n (by omega) (by omega)
        · by_cases h1825 : n < 1825
          · exact block1729 n (by omega) (by omega)
          · exact block1825 n (by omega) (by omega)
      · by_cases h2113 : n < 2113
        · by_cases h2017 : n < 2017
          · exact block1921 n (by omega) (by omega)
          · exact block2017 n (by omega) (by omega)
        · by_cases h2209 : n < 2209
          · exact block2113 n (by omega) (by omega)
          · exact block2209 n (by omega) (by omega)
    · by_cases h2689 : n < 2689
      · by_cases h2497 : n < 2497
        · by_cases h2401 : n < 2401
          · exact block2305 n (by omega) (by omega)
          · exact block2401 n (by omega) (by omega)
        · by_cases h2593 : n < 2593
          · exact block2497 n (by omega) (by omega)
          · exact block2593 n (by omega) (by omega)
      · by_cases h2881 : n < 2881
        · by_cases h2785 : n < 2785
          · exact block2689 n (by omega) (by omega)
          · exact block2785 n (by omega) (by omega)
        · by_cases h2977 : n < 2977
          · exact block2881 n (by omega) (by omega)
          · exact block2977 n (by omega) (by omega)
