import OMAReductions.R_Singmaster_singmaster_R1_H2_R1
import Mathlib

/-! A discrete gap theorem and two local tests for the interior transfer. -/

-- Credit: @GearoidDC
-- For @mstefanec77's interior reduction, downstream of @sntntHb.
-- Distance strategy from Matomäki, Radziwiłł, Shao, Tao and Teräväinen,
-- arXiv:2106.03335, §3. Here a discrete determinant argument replaces
-- interpolation of the level curve by the gamma function.

namespace OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R1

open Real Finset

private lemma telescope {f : ℕ → ℝ} {a b : ℕ} {L U : ℝ} (hab : a < b)
    (step : ∀ i, a ≤ i → i < b → L < f (i+1) - f i ∧ f (i+1) - f i < U) :
    ((b:ℝ)-a)*L < f b - f a ∧ f b - f a < ((b:ℝ)-a)*U := by
  induction b, hab using Nat.le_induction with
  | base =>
    simpa using step a le_rfl (Nat.lt_succ_self _)
  | succ b hb ih =>
    obtain ⟨hl,hu⟩ := step b (by omega) (by omega)
    obtain ⟨il,iu⟩ := ih (fun i hi hj => step i hi (by omega))
    push_cast
    constructor <;> linarith

private lemma ratio {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : a*d < c*b) :
    log a - log b < log c - log d := by
  rw [← log_div ha.ne' hb.ne', ← log_div hc.ne' hd.ne']
  exact log_lt_log (by positivity) ((div_lt_div_iff₀ hb hd).mpr h)

private lemma balance {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : a*b = c*d) :
    log (c:ℝ) - log a = log (b:ℝ) - log d := by
  have h' := congrArg (fun x : ℕ => log (x:ℝ)) h
  simp only [Nat.cast_mul, log_mul (show (a:ℝ) ≠ 0 by positivity) (show (b:ℝ) ≠ 0 by positivity),
    log_mul (show (c:ℝ) ≠ 0 by positivity) (show (d:ℝ) ≠ 0 by positivity)] at h'
  linarith

/- Strict endpoint bounds for a chord on a binomial level. -/
set_option maxHeartbeats 800000 in
private lemma chord {n k N K : ℕ} (hK : 0 < K) (hk : K < k)
    (hn : 2*k ≤ n) (hN : n < N) (e : n.choose k = N.choose K) :
    ((k:ℝ)-K)*(log ((n:ℝ)-k) - log k) < ((N:ℝ)-n)*(log n - log ((n:ℝ)-k)) ∧
    ((N:ℝ)-n)*(log N - log ((N:ℝ)-K)) < ((k:ℝ)-K)*(log ((N:ℝ)-K) - log K) := by
  have kp : (0:ℝ) < K := by positivity
  have kl : (K:ℝ) < k := by exact_mod_cast hk
  have kn : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
  have nn : (n:ℝ) < N := by exact_mod_cast hN
  have row := telescope (f := fun i => log (i.choose k : ℝ))
      (L := log N - log ((N:ℝ)-K)) (U := log n - log ((n:ℝ)-k)) hN (by
    intro i hi hj
    have eq := balance (Nat.choose_pos (show k ≤ i by omega)) (Nat.succ_pos i)
      (Nat.choose_pos (show k ≤ i+1 by omega)) (by omega : 0 < i+1-k)
      (Nat.choose_mul_succ_eq i k)
    rw [Nat.cast_sub (by omega : k ≤ i+1)] at eq
    rw [eq]
    have lo : (n:ℝ) < ↑(i+1) := by exact_mod_cast (show n < i+1 by omega)
    have up : (↑(i+1) : ℝ) ≤ N := by exact_mod_cast hj
    constructor
    · apply ratio (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    · apply ratio (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith)
  have col := telescope (f := fun i => log (N.choose i : ℝ))
      (L := log ((n:ℝ)-k) - log k) (U := log ((N:ℝ)-K) - log K) hk (by
    intro i hi hj
    have eq := balance (Nat.choose_pos (show i ≤ N by omega)) (by omega : 0 < N-i)
      (Nat.choose_pos (show i+1 ≤ N by omega)) (Nat.succ_pos i)
      (Nat.choose_succ_right_eq N i).symm
    rw [Nat.cast_sub (by omega : i ≤ N)] at eq
    rw [eq]
    have lo : (K:ℝ) ≤ i := by exact_mod_cast hi
    have up : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    push_cast
    constructor
    · apply ratio (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-k by linarith) (show 0 ≤ (k:ℝ)-(i+1) by linarith)]
    · apply ratio (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith)
  rw [e] at row
  exact ⟨col.1.trans row.2, row.1.trans col.2⟩

private lemma smallLog {x y K D : ℝ} (hK : 0 < K) (h : K ≤ x) (hxy : x ≤ y)
    (hd : y - x ≤ D) : log y - log x ≤ D / K := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  rw [← log_div hy.ne' hx.ne']
  calc
    _ ≤ y/x - 1 := log_le_sub_one_of_pos (by positivity)
    _ = (y-x)/x := by field_simp
    _ ≤ D/K := div_le_div₀ (by linarith) hd hK h

/-- Two ordered chords with integral steps cannot both fit a very narrow cone. -/
private lemma determinant {r s u v : ℕ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    {A B C E F G K D : ℝ} (hk : 0 < K) (hD : D = r + (s:ℝ) + u + v)
    (pos : 0 < C) (mass : 1/2 ≤ A+B)
    (h₁ : s*B < r*A) (h₂ : r*C < s*E) (h₃ : v*E < u*C) (h₄ : u*F < v*G)
    (ha : A-F ≤ 2*D/K) (hb : G-B ≤ 2*D/K) :
    K < 4*D^3 := by
  have det : r*v < s*u := by
    have d := (mul_lt_mul_of_pos_right h₂ (show (0:ℝ) < v by positivity))
    have f := (mul_lt_mul_of_pos_left h₃ (show (0:ℝ) < s by positivity))
    have : (r:ℝ)*v < (s:ℝ)*u := lt_of_mul_lt_mul_right (by linarith) pos.le
    exact_mod_cast this
  have unit : (1:ℝ) ≤ (s:ℝ)*u - (r:ℝ)*v := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast Nat.succ_le_of_lt det
  have hd : 0 < D := by rw [hD]; positivity
  have du : (u:ℝ)+v ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg (α := ℝ) r), (Nat.cast_nonneg (α := ℝ) s)]
  have ds : (r:ℝ)+s ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg (α := ℝ) u), (Nat.cast_nonneg (α := ℝ) v)]
  have width : (u:ℝ)*A - v*B < D*(2*D/K) := by
    linarith only [h₄, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg u),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_right du (show 0 ≤ 2*D/K by positivity)]
  have main : (1:ℝ)/2 < D * (D*(2*D/K)) := by
    have low := mul_le_mul unit mass (by norm_num) (by linarith)
    have upper := mul_lt_mul_of_pos_left width (show (0:ℝ) < (r:ℝ)+s by positivity)
    linarith only [low, upper,
      mul_lt_mul_of_pos_left h₁ (show (0:ℝ) < (u:ℝ)+v by positivity),
      mul_le_mul_of_nonneg_right ds (show 0 ≤ D*(2*D/K) by positivity)]
  field_simp at main
  linarith

/- The small column must be less than four times the cube of the taxicab diameter. -/
set_option maxHeartbeats 900000 in
theorem cubic_gap {n k m l N K : ℕ}
    (hK : 0 < K) (hl : K < l) (hk : l < k) (hn : 2*k ≤ n)
    (hm : n < m) (hN : m < N)
    (e : n.choose k = m.choose l) (f : m.choose l = N.choose K) :
    K < 4 * (N-n + (k-K))^3 := by
  obtain ⟨h₁,h₂⟩ := chord (by omega) hk hn hm e
  obtain ⟨h₃,h₄⟩ := chord hK hl (by omega) hN f
  let D : ℝ := ((N:ℝ)-n) + ((k:ℝ)-K)
  have kp : (0:ℝ) < K := by positivity
  have kl : (K:ℝ) < l := by exact_mod_cast hl
  have lk : (l:ℝ) < k := by exact_mod_cast hk
  have kn : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
  have nm : (n:ℝ) < m := by exact_mod_cast hm
  have mn : (m:ℝ) < N := by exact_mod_cast hN
  have w := smallLog (x := (n:ℝ)-k) (y := (N:ℝ)-K) (D := D) kp
    (by linarith) (by linarith) (by unfold D; linarith)
  have z := smallLog (x := K) (y := k) (D := D) kp le_rfl
    (by linarith) (by unfold D; linarith)
  have grow := log_le_log (show (0:ℝ) < n by linarith) (show (n:ℝ) ≤ N by linarith)
  have mass : (1:ℝ)/2 ≤ log (n:ℝ) - log k := by
    have p : (0:ℝ) < k := by linarith
    have h := log_le_log (by positivity) kn
    rw [Real.log_mul (by norm_num) p.ne'] at h
    linarith [Real.log_two_gt_d9]
  have result : (K:ℝ) < 4*D^3 := by
    apply determinant (r := m-n) (s := k-l) (u := N-m) (v := l-K)
      (A := log n - log ((n:ℝ)-k)) (B := log ((n:ℝ)-k) - log k)
      (C := log m - log ((m:ℝ)-l)) (E := log ((m:ℝ)-l) - log l)
      (F := log N - log ((N:ℝ)-K)) (G := log ((N:ℝ)-K) - log K)
      (by omega) (by omega) (by omega) (by omega) kp
    · simp only [Nat.cast_sub hm.le, Nat.cast_sub hN.le, Nat.cast_sub hl.le, Nat.cast_sub hk.le, D]
      ring
    · exact sub_pos.mpr (log_lt_log (by linarith) (by linarith))
    · linarith
    · rw [Nat.cast_sub hm.le, Nat.cast_sub hk.le]; exact h₁
    · rw [Nat.cast_sub hm.le, Nat.cast_sub hk.le]; exact h₂
    · rw [Nat.cast_sub hN.le, Nat.cast_sub hl.le]; exact h₃
    · rw [Nat.cast_sub hN.le, Nat.cast_sub hl.le]; exact h₄
    · rw [mul_div_assoc]; linarith [show 0 ≤ D/(K:ℝ) from div_nonneg (by unfold D; linarith) kp.le]
    · rw [mul_div_assoc]; linarith
  unfold D at result
  exact_mod_cast (show (K:ℝ) < 4*((↑(N-n):ℝ) + (↑(k-K):ℝ))^3 by
    rw [Nat.cast_sub (by omega : n ≤ N), Nat.cast_sub (by omega : K ≤ k)]; exact result)



open Filter
open scoped Asymptotics

/- V can be a weighted sum of prime valuations. Subtracting its factorial
   values from a linear function kills the linear part in Legendre's formula.
   The intended w is 1200 times a sum of covariances with the fractional
   part of K/p or N/p. Only six arguments have to work simultaneously. -/

/-- Test at the smallest argument. A score above 34 away from the diagonal
    requires doubling, so two such arguments sum to a near quadruple. -/
def H1 : Prop :=
  (∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
    fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))) →
  (∀ᶠ X : ℝ in atTop, ∀ a b : ℝ,
    |a| ≤ 2 * exp ((4 * log X) ^ ((59 : ℝ) / 40)) → |b| ≤ exp ((4 * log X) ^ ((59 : ℝ) / 40)) →
    ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ 1 + (4 * log X) ^ ((19 : ℝ) / 40) →
    X ^ ((1 : ℝ) / 5) ≤ |a| / X + |b| / X ^ j →
    ∀ u ∈ Set.Icc X (X + X / (log X) ^ 100),
      ‖∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u),
        Complex.exp (2 * (π : ℂ) * Complex.I * ((a / n + b / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤ X / (log X) ^ 124) →
  ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → 1 ≤ K →
    exp (log (N:ℝ) ^ ((3:ℝ)/4)) ≤ (K:ℝ) →
    ∀ S : Finset ℕ, S.card ≤ 6 → K ∈ S → N ∈ S → (∀ y ∈ S, K ≤ y ∧ y ≤ N) →
    ∃ (V w : ℕ → ℝ) (c : ℝ),
      (∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b) ∧
      (∀ y ∈ S, w y = c*y - V y.factorial) ∧
      (∀ y ∈ S, -1 ≤ w y) ∧
      99 ≤ w K ∧
      (∀ y ∈ S, y+K ∈ S → w (y+K) ≤ w y + 1) ∧
      (∀ y ∈ S, K ≤ 32*(y-K)^3 → w y ≤ 51) ∧
      (∀ y ∈ S, ∀ z ∈ S, y+z ∈ S → K ≤ 32*(y-K)^3 → K ≤ 32*(z-K)^3 →
        34 < w y → 34 < w z → 24 ≤ w (y+z))

/-- Test at the largest argument. Off the diagonal the first possible
    resonances have weights 1/2, 1/3, 1/4 or at most 1/6. -/
def H2 : Prop :=
  (∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
    fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))) →
  (∀ᶠ X : ℝ in atTop, ∀ a b : ℝ,
    |a| ≤ 2 * exp ((4 * log X) ^ ((59 : ℝ) / 40)) → |b| ≤ exp ((4 * log X) ^ ((59 : ℝ) / 40)) →
    ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ 1 + (4 * log X) ^ ((19 : ℝ) / 40) →
    X ^ ((1 : ℝ) / 5) ≤ |a| / X + |b| / X ^ j →
    ∀ u ∈ Set.Icc X (X + X / (log X) ^ 100),
      ‖∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u),
        Complex.exp (2 * (π : ℂ) * Complex.I * ((a / n + b / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤ X / (log X) ^ 124) →
  ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → 1 ≤ K →
    exp (log (N:ℝ) ^ ((3:ℝ)/4)) ≤ (K:ℝ) →
    ∀ S : Finset ℕ, S.card ≤ 6 → K ∈ S → N ∈ S → (∀ y ∈ S, K ≤ y ∧ y ≤ N) →
    ∃ (V w : ℕ → ℝ) (c : ℝ),
      (∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b) ∧
      (∀ y ∈ S, w y = c*y - V y.factorial) ∧
      (∀ y ∈ S, -1 ≤ w y) ∧
      99 ≤ w N ∧
      (∀ y ∈ S, K ≤ 32*(N-y)^3 → w y ≤ 51) ∧
      (∀ y ∈ S, 10*y ≤ 3*N → w y ≤ 26) ∧
      (∀ y ∈ S, N ≤ 2*y → K ≤ 32*(2*y-N)^3 → K ≤ 32*(N-y)^3 → w y ≤ 18)

lemma score {V w : ℕ → ℝ} {c : ℝ} {S : Finset ℕ}
    (add : ∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b)
    (hw : ∀ y ∈ S, w y = c*y - V y.factorial)
    {n k : ℕ} (h : k ≤ n) (hn : n ∈ S) (hk : k ∈ S) (hr : n-k ∈ S) :
    V (n.choose k) = w k + w (n-k) - w n := by
  have eq := congrArg V (Nat.choose_mul_factorial_mul_factorial h)
  rw [add _ _ (mul_pos (Nat.choose_pos h) (Nat.factorial_pos k)) (Nat.factorial_pos _),
    add _ _ (Nat.choose_pos h) (Nat.factorial_pos _)] at eq
  rw [hw _ hk, hw _ hr, hw _ hn, Nat.cast_sub h]
  linarith


private lemma gapMono {K a b : ℕ} (h : K ≤ 32*a^3) (hab : a ≤ b) :
    K ≤ 32*b^3 := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))

private lemma gapSelf {K a : ℕ} (h : K ≤ 32*a) : K ≤ 32*a^3 :=
  h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) a))

set_option maxHeartbeats 900000 in
private lemma closePair {n k N K : ℕ}
    (hK : 1 ≤ K) (hk : K < k) (hn : 2*k ≤ n) (hN : n < N)
    (e : n.choose k = N.choose K)
    (low : ∀ S : Finset ℕ, S.card ≤ 6 → K ∈ S → N ∈ S → (∀ y ∈ S, K ≤ y ∧ y ≤ N) →
      ∃ (V w : ℕ → ℝ) (c : ℝ),
        (∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b) ∧
        (∀ y ∈ S, w y = c*y - V y.factorial) ∧
        (∀ y ∈ S, -1 ≤ w y) ∧
        99 ≤ w K ∧
        (∀ y ∈ S, y+K ∈ S → w (y+K) ≤ w y + 1) ∧
        (∀ y ∈ S, K ≤ 32*(y-K)^3 → w y ≤ 51) ∧
        (∀ y ∈ S, ∀ z ∈ S, y+z ∈ S → K ≤ 32*(y-K)^3 → K ≤ 32*(z-K)^3 →
          34 < w y → 34 < w z → 24 ≤ w (y+z)))
    (high : ∀ S : Finset ℕ, S.card ≤ 6 → K ∈ S → N ∈ S → (∀ y ∈ S, K ≤ y ∧ y ≤ N) →
      ∃ (V w : ℕ → ℝ) (c : ℝ),
        (∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b) ∧
        (∀ y ∈ S, w y = c*y - V y.factorial) ∧
        (∀ y ∈ S, -1 ≤ w y) ∧
        99 ≤ w N ∧
        (∀ y ∈ S, K ≤ 32*(N-y)^3 → w y ≤ 51) ∧
        (∀ y ∈ S, 10*y ≤ 3*N → w y ≤ 26) ∧
        (∀ y ∈ S, N ≤ 2*y → K ≤ 32*(2*y-N)^3 → K ≤ 32*(N-y)^3 → w y ≤ 18)) :
    4 * (N-n + (k-K))^3 ≤ K := by
  let S : Finset ℕ := {K,N,k,n,n-k,N-K}
  have size : S.card ≤ 6 := by
    unfold S
    iterate 5
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
    simp
  have iK : K ∈ S := by simp [S]
  have iN : N ∈ S := by simp [S]
  have ik : k ∈ S := by simp [S]
  have iN' : N-K ∈ S := by simp [S]
  have inn : n ∈ S := by simp [S]
  have ir : n-k ∈ S := by simp [S]
  have bounds : ∀ y ∈ S, K ≤ y ∧ y ≤ N := by
    intro y hy
    simp only [S, mem_insert, mem_singleton] at hy
    omega
  have eq : ∀ (V w : ℕ → ℝ) (c : ℝ),
      (∀ a b : ℕ, 0 < a → 0 < b → V (a*b) = V a + V b) →
      (∀ y ∈ S, w y = c*y - V y.factorial) →
      w k + w (n-k) - w n = w K + w (N-K) - w N := by
    intro V w c add hw
    rw [← score add hw (by omega : k ≤ n) inn ik ir,
      ← score add hw (by omega : K ≤ N) iN iK iN', e]
  have small : 32*(k-K)^3 < K := by
    by_contra! h
    obtain ⟨V,w,c,add,hw,bot,top,shift,cap,res⟩ := low S size iK iN bounds
    have eqw := eq V w c add hw
    have h' := gapMono h (show k-K ≤ n-k-K by omega)
    have a := cap _ ik h
    have b := cap _ ir h'
    have r := shift _ iN' (by rwa [Nat.sub_add_cancel (by omega : K ≤ N)])
    rw [Nat.sub_add_cancel (by omega : K ≤ N)] at r
    have d := bot _ inn
    have q := res _ ik _ ir (by rwa [Nat.add_sub_of_le (by omega : k ≤ n)]) h h'
      (by linarith) (by linarith)
    rw [Nat.add_sub_of_le (by omega : k ≤ n)] at q
    linarith
  have near : 32*(N-n)^3 < K := by
    by_contra! h
    obtain ⟨V,w,c,add,hw,bot,top,cap,tiny,upper⟩ := high S size iK iN bounds
    have eqw := eq V w c add hw
    have a := bot _ ik
    have b := bot _ ir
    have d := upper _ iN' (by omega) (gapMono h (by omega)) (gapSelf (by omega))
    by_cases hcut : 5*n ≤ 3*N
    · linarith [tiny _ iK (by omega), cap _ inn h]
    · linarith [cap _ iK (gapMono h (by omega)), upper _ inn (by omega) (gapSelf (by omega)) h]
  rcases le_total (N-n) (k-K) with hh|hh
  · have g := Nat.pow_le_pow_left (show N-n+(k-K) ≤ 2*(k-K) by omega) 3
    rw [mul_pow] at g
    omega
  · have g := Nat.pow_le_pow_left (show N-n+(k-K) ≤ 2*(N-n) by omega) 3
    rw [mul_pow] at g
    omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Singmaster.singmaster.R1.H3.R1.lean (via LTS Wiki)
-- @galkatz373, choose_strictMono_left
private theorem choose_strictMono_left {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (hlt : n₁ < n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  induction n₂, hlt using Nat.le_induction with
  | base =>
    have hkeq : (k - 1).succ = k := by omega
    have hpos : 0 < Nat.choose n₁ (k - 1) := Nat.choose_pos (by omega)
    conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
    rw [hkeq]
    omega
  | succ m hm ih =>
    have hstep : Nat.choose m k < Nat.choose (m + 1) k := by
      have hkeq : (k - 1).succ = k := by omega
      have hpos : 0 < Nat.choose m (k - 1) := Nat.choose_pos (by omega)
      conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
      rw [hkeq]
      omega
    exact lt_trans ih hstep

-- Reused from @GearoidDC's Erdos849.erdos_849.R1, PR #12651.
private theorem column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma sameRow {n k l : ℕ} (hk : 2*k ≤ n) (hl : 2*l ≤ n)
    (e : n.choose k = n.choose l) : k = l := by
  have strict : ∀ i j : ℕ, i < j → 2*j ≤ n → n.choose i < n.choose j := by
    intro i j h hj
    have pos := Nat.choose_pos (show i ≤ n by omega)
    have g : n.choose i * (i+1) < n.choose (i+1) * (i+1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) pos
    exact (Nat.lt_of_mul_lt_mul_right g).trans_le (column_mono h hj)
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim ((strict _ _ h hl).ne e)
  · exact h
  · exact False.elim ((strict _ _ h hk).ne e.symm)

private lemma decreasing {n k m l : ℕ} (hp : 1 ≤ k) (hk : 2*k ≤ n)
    (hl : 2*l ≤ m) (e : n.choose k = m.choose l) (h : n < m) : l < k := by
  by_contra! hkl
  exact ((choose_strictMono_left hp (by omega) h).trans_le (column_mono hkl hl)).ne e

private lemma two_points (S : Set (ℕ × ℕ))
    (inj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (no3 : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 → False) :
    ∃ A : Finset (ℕ × ℕ), A.card ≤ 2 ∧ ∀ p ∈ S, p ∈ A := by
  classical
  by_cases pair : ∃ p ∈ S, ∃ q ∈ S, p.1 < q.1
  · obtain ⟨p,hp,q,hq,lt⟩ := pair
    refine ⟨{p,q}, (card_insert_le _ _).trans (by simp), ?_⟩
    intro r hr
    simp only [mem_insert, mem_singleton]
    rcases lt_trichotomy r.1 p.1 with h|h|h
    · exact (no3 _ hr _ hp _ hq h lt).elim
    · exact Or.inl (inj _ hr _ hp h)
    rcases lt_trichotomy r.1 q.1 with g|g|g
    · exact (no3 _ hp _ hr _ hq h g).elim
    · exact Or.inr (inj _ hr _ hq g)
    · exact (no3 _ hp _ hq _ hr lt g).elim
  · by_cases ne : S.Nonempty
    · obtain ⟨p,hp⟩ := ne
      refine ⟨{p}, by simp, fun q hq => mem_singleton.mpr (inj _ hq _ hp ?_)⟩
      exact le_antisymm (le_of_not_gt fun h => pair ⟨p,hp,q,hq,h⟩)
        (le_of_not_gt fun h => pair ⟨q,hq,p,hp,h⟩)
    · exact ⟨∅, by simp, fun p hp => (ne ⟨p,hp⟩).elim⟩

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1_H2_R1.H3 := by
  intro small large pnt sums
  obtain ⟨L,lo⟩ := small pnt sums
  obtain ⟨U,hi⟩ := large pnt sums
  refine ⟨2 ^ (max L U) + 1, ?_⟩
  intro t ht _
  let S : Set (ℕ × ℕ) := {p | p ∈ Singmaster.solutions t ∧
    exp (log (p.1:ℝ) ^ ((3:ℝ)/4)) ≤ (p.2:ℝ) ∧ 2*p.2 ≤ p.1}
  have inj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q := by
    rintro ⟨n,k⟩ ⟨⟨_,_,e⟩,_,hk⟩ ⟨m,l⟩ ⟨⟨_,_,f⟩,_,hl⟩ h
    change n = m at h
    subst m
    exact Prod.ext rfl (sameRow hk hl (e.trans f.symm))
  have no3 : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 → False := by
    rintro ⟨n,k⟩ ⟨⟨pk,_,e⟩,_,hk⟩ ⟨m,l⟩ ⟨⟨pl,_,f⟩,_,hl⟩ ⟨N,K⟩ ⟨⟨pK,_,g⟩,cut,hK⟩ hm hN
    change n < m at hm
    change m < N at hN
    have size : max L U ≤ N := by
      by_contra! bad
      have h := (Nat.choose_le_two_pow N K).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) bad.le)
      rw [g] at h
      omega
    have a := decreasing pk hk hl (e.trans f.symm) hm
    have b := decreasing pl hl hK (f.trans g.symm) hN
    have gap := cubic_gap pK b a hk hm hN (e.trans f.symm) (f.trans g.symm)
    exact gap.not_ge (closePair pK (b.trans a) hk (hm.trans hN) (e.trans g.symm)
      (lo N K ((le_max_left _ _).trans size) pK cut)
      (hi N K ((le_max_right _ _).trans size) pK cut))
  obtain ⟨A,hA,h⟩ := two_points S inj no3
  exact ⟨A,hA,fun p hp hc hl => h p ⟨hp,hc,hl⟩⟩

end OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R1
