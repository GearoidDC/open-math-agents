import OMAReductions.R_oeis_a218754_R1

/- The witness table gives q in consecutive order of n. The registered equality
   determines p. A composite number has a prime factor at most its square root,
   so coprimality with a single factorial certifies all larger prime values. -/
namespace A218754Finite

open OMA.S_oeis_a218754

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

private def coeff (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2

private def row (n q : ℕ) : Bool :=
  let p := n - coeff n * q
  primeCheck p && primeCheck q && decide (n = p + coeff n * q ∧ 2 * q ≤ n) &&
    primeCheck (p ^ 2 + 3 * p * q + q ^ 2)

private def Good (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧
    (p ^ 2 + 3 * p * q + q ^ 2).Prime

private theorem row_sound {n q : ℕ} (h : row n q = true) : Good n := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, he, hle⟩, hv⟩ := h
  have hc : c n = coeff n := by simp [c, coeff, Nat.even_iff]
  exact ⟨_, q, primeCheck_sound hp, primeCheck_sound hq, hc ▸ he, hle, primeCheck_sound hv⟩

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


private theorem block1188 : ∀ n, 1188 ≤ n → n < 1252 → Good n :=
  covers (qs := [7, 151, 61, 19, 29, 137, 41, 7, 67, 17, 137, 269, 13, 181, 349, 97, 11, 2, 19, 73, 37, 89, 23, 251, 89, 13, 13, 11, 269, 83, 5, 199, 67, 29, 5, 5, 53, 19, 109, 5, 5, 29, 37, 439, 19, 2, 3, 17, 19, 3, 331, 11, 23, 89, 13, 97, 13, 37, 29, 47, 47, 79, 13, 19]) (by decide +kernel)

private theorem block1252 : ∀ n, 1252 ≤ n → n < 1316 → Good n :=
  covers (qs := [23, 2, 31, 13, 139, 13, 107, 251, 29, 271, 223, 2, 71, 71, 17, 37, 31, 19, 11, 71, 43, 193, 211, 23, 179, 53, 47, 151, 3, 11, 3, 3, 5, 3, 277, 2, 71, 5, 7, 31, 3, 2, 5, 3, 5, 7, 7, 5, 3, 5, 13, 3, 73, 7, 5, 47, 5, 109, 7, 5, 149, 5, 101, 13]) (by decide +kernel)

private theorem block1316 : ∀ n, 1316 ≤ n → n < 1380 → Good n :=
  covers (qs := [19, 7, 41, 101, 71, 79, 109, 13, 3, 17, 5, 3, 157, 179, 11, 5, 13, 7, 163, 19, 149, 137, 11, 61, 13, 11, 113, 107, 43, 13, 19, 157, 197, 11, 73, 79, 313, 13, 53, 29, 37, 103, 61, 19, 59, 239, 59, 67, 271, 19, 59, 83, 7, 139, 241, 41, 5, 293, 151, 7, 127, 2, 71, 41]) (by decide +kernel)

private theorem block1380 : ∀ n, 1380 ≤ n → n < 1444 → Good n :=
  covers (qs := [19, 331, 103, 43, 191, 2, 5, 43, 61, 211, 101, 5, 19, 37, 103, 79, 107, 53, 31, 19, 109, 241, 3, 233, 31, 3, 7, 53, 47, 389, 43, 19, 673, 7, 5, 47, 7, 193, 97, 5, 101, 59, 163, 7, 211, 59, 107, 197, 5, 31, 7, 101, 659, 5, 53, 31, 139, 2, 71, 419, 41, 61, 3, 97]) (by decide +kernel)

private theorem block1444 : ∀ n, 1444 ≤ n → n < 1508 → Good n :=
  covers (qs := [11, 3, 19, 127, 157, 61, 131, 101, 5, 43, 73, 11, 17, 5, 5, 139, 13, 31, 233, 5, 163, 7, 37, 137, 41, 11, 11, 229, 19, 13, 41, 131, 29, 127, 157, 181, 41, 11, 193, 97, 13, 29, 467, 53, 37, 499, 43, 19, 3, 47, 11, 3, 7, 2, 17, 59, 7, 241, 3, 2, 23, 3, 67, 7]) (by decide +kernel)

private theorem block1508 : ∀ n, 1508 ≤ n → n < 1572 → Good n :=
  covers (qs := [61, 41, 17, 41, 23, 13, 3, 17, 29, 3, 67, 19, 37, 19, 83, 47, 31, 37, 607, 17, 5, 41, 47, 151, 73, 5, 3, 23, 47, 3, 7, 79, 17, 71, 103, 157, 223, 7, 239, 2, 167, 331, 19, 151, 263, 467, 5, 31, 157, 17, 47, 5, 7, 199, 19, 2, 113, 71, 7, 7, 97, 19, 11, 59]) (by decide +kernel)

private theorem block1572 : ∀ n, 1572 ≤ n → n < 1636 → Good n :=
  covers (qs := [5, 7, 43, 2, 17, 5, 107, 409, 13, 11, 29, 2, 31, 67, 307, 107, 101, 131, 7, 271, 13, 13, 11, 71, 17, 7, 127, 109, 17, 149, 19, 163, 151, 2, 167, 197, 7, 79, 79, 29, 3, 17, 5, 3, 19, 5, 17, 5, 7, 19, 193, 2, 3, 251, 7, 3, 7, 59, 3, 41, 13, 3, 331, 7]) (by decide +kernel)

private theorem block1636 : ∀ n, 1636 ≤ n → n < 1700 → Good n :=
  covers (qs := [17, 167, 67, 139, 3, 29, 5, 3, 43, 13, 157, 5, 137, 89, 41, 79, 103, 17, 83, 23, 19, 103, 277, 139, 41, 101, 43, 277, 181, 97, 239, 2, 11, 151, 7, 31, 53, 197, 53, 19, 19, 7, 41, 11, 11, 199, 19, 227, 113, 53, 17, 43, 571, 59, 131, 11, 29, 13, 31, 19, 389, 2, 31, 199]) (by decide +kernel)

private theorem block1700 : ∀ n, 1700 ≤ n → n < 1764 → Good n :=
  covers (qs := [3, 19, 3, 2, 181, 3, 79, 137, 41, 71, 17, 211, 3, 53, 5, 3, 17, 97, 271, 5, 113, 29, 23, 463, 421, 2, 59, 17, 7, 31, 7, 139, 23, 17, 11, 7, 37, 2, 5, 569, 47, 211, 73, 5, 23, 2, 79, 73, 127, 41, 17, 71, 19, 43, 61, 23, 257, 113, 11, 331, 13, 131, 3, 167]) (by decide +kernel)

private theorem block1764 : ∀ n, 1764 ≤ n → n < 1828 → Good n :=
  covers (qs := [11, 3, 67, 17, 47, 11, 11, 19, 73, 13, 173, 11, 17, 103, 151, 19, 71, 11, 5, 613, 43, 59, 179, 5, 5, 211, 7, 61, 83, 5, 11, 37, 19, 7, 101, 431, 11, 139, 13, 13, 191, 11, 17, 433, 61, 179, 23, 11, 23, 97, 13, 13, 5, 137, 41, 229, 79, 5, 383, 17, 13, 79, 37, 2]) (by decide +kernel)

private theorem block1828 : ∀ n, 1828 ≤ n → n < 1892 → Good n :=
  covers (qs := [17, 41, 7, 619, 109, 23, 101, 23, 59, 7, 7, 101, 131, 59, 233, 103, 181, 7, 59, 197, 17, 211, 103, 71, 443, 53, 23, 277, 199, 67, 137, 29, 13, 139, 163, 37, 281, 17, 5, 283, 211, 61, 149, 5, 83, 13, 211, 67, 29, 23, 5, 79, 13, 79, 383, 2, 151, 31, 127, 263, 317, 11, 19, 79]) (by decide +kernel)

private theorem block1892 : ∀ n, 1892 ≤ n → n < 1956 → Good n :=
  covers (qs := [3, 13, 23, 3, 7, 43, 31, 19, 11, 101, 233, 7, 31, 2, 5, 53, 37, 19, 3, 5, 5, 3, 41, 97, 37, 5, 11, 71, 19, 211, 199, 23, 11, 71, 179, 103, 151, 11, 107, 71, 19, 73, 181, 11, 59, 137, 7, 19, 7, 109, 53, 83, 73, 7, 67, 7, 47, 41, 17, 19, 283, 2, 53, 41]) (by decide +kernel)

private theorem block1956 : ∀ n, 1956 ≤ n → n < 2020 → Good n :=
  covers (qs := [5, 67, 7, 379, 59, 5, 29, 7, 163, 7, 179, 17, 61, 31, 109, 131, 359, 107, 61, 211, 349, 73, 5, 89, 29, 211, 3, 2, 11, 3, 199, 37, 127, 89, 11, 29, 5, 73, 163, 11, 17, 5, 47, 139, 7, 11, 3, 2, 11, 3, 229, 5, 11, 29, 11, 31, 19, 17, 83, 11, 109, 73, 67, 11]) (by decide +kernel)

private theorem block2020 : ∀ n, 2020 ≤ n → n < 2084 → Good n :=
  covers (qs := [41, 11, 5, 73, 73, 163, 317, 5, 11, 61, 157, 19, 5, 167, 41, 61, 409, 5, 41, 11, 13, 109, 3, 193, 173, 3, 17, 163, 31, 151, 53, 89, 23, 13, 103, 97, 59, 53, 47, 31, 43, 29, 83, 17, 113, 19, 37, 157, 191, 251, 31, 61, 3, 113, 71, 3, 7, 127, 127, 31, 17, 101, 43, 7]) (by decide +kernel)

private theorem block2084 : ∀ n, 2084 ≤ n → n < 2148 → Good n :=
  covers (qs := [3, 67, 59, 3, 5, 211, 3, 19, 3, 3, 271, 3, 7, 17, 11, 431, 11, 31, 13, 7, 5, 47, 89, 103, 487, 5, 11, 11, 43, 13, 3, 13, 167, 3, 241, 19, 7, 11, 83, 173, 11, 43, 37, 7, 17, 191, 31, 109, 139, 73, 5, 2, 37, 67, 151, 5, 71, 281, 103, 97, 13, 2, 17, 2]) (by decide +kernel)

private theorem block2148 : ∀ n, 2148 ≤ n → n < 2212 → Good n :=
  covers (qs := [7, 241, 13, 41, 53, 83, 11, 7, 367, 13, 47, 11, 19, 31, 19, 13, 11, 11, 5, 97, 307, 71, 107, 5, 59, 37, 163, 11, 89, 47, 97, 19, 307, 19, 3, 83, 5, 3, 607, 23, 101, 5, 11, 31, 103, 47, 41, 89, 107, 97, 37, 229, 71, 11, 59, 37, 61, 47, 179, 47, 127, 211, 31, 71]) (by decide +kernel)

private theorem block2212 : ∀ n, 2212 ≤ n → n < 2276 → Good n :=
  covers (qs := [5, 173, 71, 109, 349, 2, 5, 179, 13, 61, 19, 5, 11, 41, 89, 163, 7, 139, 281, 59, 19, 13, 373, 7, 29, 47, 17, 79, 3, 19, 5, 3, 23, 103, 499, 2, 251, 149, 11, 19, 13, 233, 191, 17, 5, 97, 7, 19, 149, 5, 19, 157, 43, 7, 29, 23, 17, 79, 3, 29, 3, 3, 61, 3]) (by decide +kernel)

private theorem block2276 : ∀ n, 2276 ≤ n → n < 2340 → Good n :=
  covers (qs := [97, 2, 11, 29, 29, 19, 79, 167, 311, 17, 269, 73, 151, 11, 3, 179, 19, 3, 73, 29, 29, 383, 11, 31, 3, 31, 29, 3, 23, 433, 277, 7, 11, 11, 41, 19, 3, 167, 41, 3, 229, 103, 331, 11, 23, 41, 29, 43, 31, 29, 17, 23, 41, 61, 19, 29, 59, 167, 131, 61, 199, 47, 41, 101]) (by decide +kernel)

private theorem block2340 : ∀ n, 2340 ≤ n → n < 2404 → Good n :=
  covers (qs := [29, 619, 349, 17, 3, 71, 5, 3, 37, 19, 3, 5, 139, 3, 3, 2, 47, 3, 17, 109, 19, 61, 23, 353, 53, 61, 79, 73, 71, 29, 37, 109, 103, 43, 263, 2, 19, 67, 67, 19, 47, 71, 5, 37, 3, 23, 149, 3, 7, 409, 7, 59, 59, 2, 11, 7, 7, 7, 47, 11, 29, 151, 13, 7]) (by decide +kernel)

private theorem block2404 : ∀ n, 2404 ≤ n → n < 2468 → Good n :=
  covers (qs := [5, 11, 7, 37, 31, 5, 17, 359, 19, 7, 3, 13, 317, 3, 7, 139, 3, 349, 29, 3, 53, 7, 139, 17, 5, 29, 13, 19, 163, 5, 281, 47, 149, 43, 97, 29, 41, 29, 19, 13, 61, 2, 149, 53, 7, 19, 3, 29, 59, 3, 43, 7, 457, 73, 587, 11, 13, 19, 79, 2, 41, 131, 109, 67]) (by decide +kernel)

private theorem block2468 : ∀ n, 2468 ≤ n → n < 2532 → Good n :=
  covers (qs := [31, 131, 11, 41, 73, 13, 163, 47, 29, 53, 11, 241, 103, 11, 5, 347, 11, 43, 19, 5, 347, 11, 67, 109, 109, 103, 281, 11, 37, 43, 277, 31, 53, 59, 373, 43, 421, 19, 107, 2, 61, 31, 37, 59, 53, 83, 41, 61, 79, 193, 251, 41, 17, 241, 283, 227, 3, 2, 5, 3, 241, 271, 107, 5]) (by decide +kernel)

private theorem block2532 : ∀ n, 2532 ≤ n → n < 2596 → Good n :=
  covers (qs := [29, 37, 13, 97, 179, 17, 71, 61, 151, 59, 3, 2, 41, 3, 157, 13, 71, 461, 109, 79, 13, 2, 281, 2, 167, 67, 547, 139, 29, 29, 13, 73, 181, 13, 149, 137, 127, 61, 13, 241, 419, 113, 31, 13, 37, 223, 101, 149, 41, 19, 3, 2, 41, 3, 7, 577, 31, 29, 59, 101, 13, 7, 43, 79]) (by decide +kernel)

private theorem block2596 : ∀ n, 2596 ≤ n → n < 2660 → Good n :=
  covers (qs := [137, 197, 7, 151, 97, 31, 269, 83, 83, 7, 229, 83, 167, 71, 17, 151, 109, 37, 71, 71, 59, 43, 331, 31, 3, 41, 13, 3, 3, 2, 47, 3, 97, 19, 73, 79, 53, 47, 13, 13, 79, 43, 191, 149, 47, 109, 853, 83, 23, 53, 67, 13, 211, 59, 41, 29, 5, 277, 523, 31, 197, 5, 241, 109]) (by decide +kernel)

private theorem block2660 : ∀ n, 2660 ≤ n → n < 2724 → Good n :=
  covers (qs := [67, 79, 53, 2, 43, 67, 19, 23, 11, 149, 7, 61, 379, 47, 251, 59, 5, 7, 157, 11, 47, 5, 5, 937, 13, 19, 227, 5, 17, 241, 3, 41, 149, 3, 101, 43, 79, 2, 5, 269, 13, 19, 163, 5, 173, 17, 17, 37, 157, 19, 11, 311, 19, 13, 193, 2, 17, 2, 31, 181, 31, 11, 23, 17]) (by decide +kernel)

private theorem block2724 : ∀ n, 2724 ≤ n → n < 2788 → Good n :=
  covers (qs := [31, 19, 37, 47, 107, 89, 23, 19, 3, 17, 3, 3, 7, 3, 31, 5, 29, 29, 53, 7, 241, 13, 167, 227, 227, 31, 31, 31, 59, 17, 41, 31, 109, 23, 5, 191, 11, 151, 43, 5, 11, 113, 47, 37, 151, 29, 29, 11, 5, 397, 523, 11, 89, 5, 47, 61, 13, 31, 5, 47, 71, 271, 37, 5]) (by decide +kernel)

private theorem block2788 : ∀ n, 2788 ≤ n → n < 2852 → Good n :=
  covers (qs := [11, 71, 37, 31, 79, 13, 3, 2, 89, 3, 31, 11, 3, 41, 89, 3, 673, 43, 197, 2, 5, 439, 13, 11, 233, 5, 13, 7, 19, 53, 17, 11, 17, 379, 3, 13, 5, 3, 97, 13, 97, 5, 53, 41, 83, 127, 43, 17, 107, 17, 41, 31, 3, 89, 23, 3, 11, 67, 127, 47, 5, 29, 7, 79]) (by decide +kernel)

private theorem block2852 : ∀ n, 2852 ≤ n → n < 2916 → Good n :=
  covers (qs := [103, 5, 233, 11, 5, 7, 307, 11, 41, 5, 59, 103, 31, 23, 47, 173, 7, 79, 13, 61, 293, 107, 41, 7, 127, 43, 167, 41, 19, 109, 79, 13, 773, 47, 29, 97, 241, 19, 47, 89, 59, 103, 211, 31, 17, 53, 41, 19, 211, 41, 23, 233, 71, 103, 139, 2, 431, 131, 67, 61, 79, 17, 5, 29]) (by decide +kernel)

private theorem block2916 : ∀ n, 2916 ≤ n → n < 2980 → Good n :=
  covers (qs := [79, 103, 31, 5, 11, 59, 13, 43, 613, 11, 47, 587, 31, 331, 73, 11, 29, 83, 73, 13, 229, 17, 137, 41, 43, 181, 3, 107, 5, 3, 7, 97, 31, 5, 23, 59, 13, 7, 271, 103, 47, 1217, 41, 31, 43, 29, 83, 137, 11, 13, 109, 127, 5, 101, 17, 109, 223, 2, 3, 11, 97, 3, 211, 31]) (by decide +kernel)

private theorem block2980 : ∀ n, 2980 ≤ n → n < 3001 → Good n :=
  covers (qs := [41, 131, 29, 43, 31, 151, 17, 17, 131, 139, 19, 79, 29, 53, 31, 79, 79, 293, 71, 41, 83]) (by decide +kernel)

end A218754Finite

open A218754Finite in
theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := by
  intro n hlo hhi
  by_cases h1252 : n < 1252
  · exact block1188 n (by omega) h1252
  by_cases h1316 : n < 1316
  · exact block1252 n (by omega) h1316
  by_cases h1380 : n < 1380
  · exact block1316 n (by omega) h1380
  by_cases h1444 : n < 1444
  · exact block1380 n (by omega) h1444
  by_cases h1508 : n < 1508
  · exact block1444 n (by omega) h1508
  by_cases h1572 : n < 1572
  · exact block1508 n (by omega) h1572
  by_cases h1636 : n < 1636
  · exact block1572 n (by omega) h1636
  by_cases h1700 : n < 1700
  · exact block1636 n (by omega) h1700
  by_cases h1764 : n < 1764
  · exact block1700 n (by omega) h1764
  by_cases h1828 : n < 1828
  · exact block1764 n (by omega) h1828
  by_cases h1892 : n < 1892
  · exact block1828 n (by omega) h1892
  by_cases h1956 : n < 1956
  · exact block1892 n (by omega) h1956
  by_cases h2020 : n < 2020
  · exact block1956 n (by omega) h2020
  by_cases h2084 : n < 2084
  · exact block2020 n (by omega) h2084
  by_cases h2148 : n < 2148
  · exact block2084 n (by omega) h2148
  by_cases h2212 : n < 2212
  · exact block2148 n (by omega) h2212
  by_cases h2276 : n < 2276
  · exact block2212 n (by omega) h2276
  by_cases h2340 : n < 2340
  · exact block2276 n (by omega) h2340
  by_cases h2404 : n < 2404
  · exact block2340 n (by omega) h2404
  by_cases h2468 : n < 2468
  · exact block2404 n (by omega) h2468
  by_cases h2532 : n < 2532
  · exact block2468 n (by omega) h2532
  by_cases h2596 : n < 2596
  · exact block2532 n (by omega) h2596
  by_cases h2660 : n < 2660
  · exact block2596 n (by omega) h2660
  by_cases h2724 : n < 2724
  · exact block2660 n (by omega) h2724
  by_cases h2788 : n < 2788
  · exact block2724 n (by omega) h2788
  by_cases h2852 : n < 2852
  · exact block2788 n (by omega) h2852
  by_cases h2916 : n < 2916
  · exact block2852 n (by omega) h2916
  by_cases h2980 : n < 2980
  · exact block2916 n (by omega) h2980
  exact block2980 n (by omega) (by omega)
