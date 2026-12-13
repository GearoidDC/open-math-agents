import OMAReductions.R_Singmaster_singmaster_R1_H2_R1
import Mathlib

/-! Uniform mixed reciprocal sums. Credit: @GearoidDC for @mstefanec77's reduction.
Following Matomäki, Radziwiłł, Shao, Tao and Teräväinen, arXiv:2106.03335,
Prop. 4.2. Here the exceptional set for ALL tested derivatives fits into
one interval: adjacent binomial coefficients separate the orders.
For f(t) = X g₀(t)/t, the recursion below represents
gᵣ(t) = (-1)^r t^(r+1) f^(r)(t)/(X r!). -/

namespace OMA.R_Singmaster_singmaster_R1_H2_R1_H2_R1
open Real Filter Finset

private lemma recurrence (d r : ℕ) :
    (↑((d+(r+1)).choose d):ℝ) * (r+1:ℝ) =
    (↑((d+r).choose d):ℝ) * ((d:ℝ)+r+1) := by
  have h := Nat.choose_mul_succ_eq (d+r) d
  rw [show d+r+1-d = r+1 by omega, Nat.add_assoc d r 1] at h
  exact_mod_cast h.symm

private lemma spacing {d r s : ℕ} (hd : 1 ≤ d) (hrs : r < s) {L : ℝ}
    (hL : 10 ≤ L) (hs : (s:ℝ) ≤ L) :
    (↑((d+r).choose d):ℝ) * (1 + 1/L) ≤ (↑((d+s).choose d):ℝ) := by
  have h : (r:ℝ) + 1 ≤ L := (show (r:ℝ)+1 ≤ s by exact_mod_cast hrs).trans hs
  have hp : (0:ℝ) < L := by linarith
  have rp : 0 < (r:ℝ)+1 := by positivity
  calc
    _ ≤ (↑((d+r).choose d):ℝ) * (1 + 1/((r:ℝ)+1)) := by
      gcongr
    _ ≤ (↑((d+(r+1)).choose d):ℝ) := by
      apply le_of_mul_le_mul_right _ rp
      rw [recurrence, mul_assoc, add_mul, one_mul, one_div, inv_mul_cancel₀ rp.ne']
      exact mul_le_mul_of_nonneg_left (by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd])
        (by positivity)
    _ ≤ _ := by exact_mod_cast Nat.choose_le_choose d (show d+(r+1) ≤ d+s by omega)

private lemma slow {X L t : ℝ} {d : ℕ} (hX : 0 < X) (hL : 10 ≤ L)
    (hd : (d:ℝ) ≤ 4*L) (ht : t ∈ Set.Icc X (X + X/L^100)) :
    1 - 1/L^2 ≤ (X/t)^d ∧ (X/t)^d ≤ 1 := by
  have h : 0 < L := by linarith
  have hp : 0 < t := hX.trans_le ht.1
  have h4 : 4*L^3 ≤ L^100 := by
    calc
      _ ≤ L^4 := by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ L by linarith) (pow_nonneg h.le 3)]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have he : 1 ≤ L^100 := one_le_pow₀ (by linarith)
  have ratio : -(1/L^100) ≤ X/t - 1 := by
    have q := div_le_div_of_nonneg_right ht.1 (show 0 ≤ L^100 by positivity)
    rw [le_sub_iff_add_le, le_div_iff₀ hp]
    rw [add_mul, neg_mul, one_div, inv_mul_eq_div]
    linarith [ht.2]
  constructor
  · have u := one_add_mul_le_pow (show -2 ≤ X/t - 1 by linarith [div_pos hX hp]) d
    rw [add_sub_cancel] at u
    have z : 4*L * (1/L^100) ≤ 1/L^2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/L^100 by positivity)]
  · exact pow_le_one₀ (by positivity) ((div_le_one hp).mpr ht.1)

private lemma spatial {X L t u : ℝ} {d : ℕ} (hX : 0 < X) (hL : 10 ≤ L)
    (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ 4*L) (ht : t ∈ Set.Icc X (X + X/L^100))
    (hu : u ∈ Set.Icc X (X + X/L^100)) (htu : t ≤ u) :
    u - t ≤ 4*X*((X/t)^d - (X/u)^d) := by
  have hp := hX.trans_le ht.1
  have hq := hX.trans_le hu.1
  have hh : (1:ℝ)/2 ≤ (X/t)^d := by
    have p : 2 ≤ L^2 := by nlinarith
    linarith [(slow hX hL hd' ht).1, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) p]
  have uu : u ≤ 2*X := by
    linarith [hu.2, div_le_self hX.le (show 1 ≤ L^100 from one_le_pow₀ (by linarith))]
  have a : (X/u)^d ≤ (X/t)^d * (t/u) := by
    calc
      _ = (X/t)^d * (t/u)^d := by rw [← mul_pow, div_mul_div_cancel₀ hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa using pow_le_pow_of_le_one (div_nonneg hp.le hq.le) ((div_le_one hq).mpr htu) hd)
        (by positivity)
  have b : u * (1-t/u) = u-t := by field_simp
  have q : u ≤ 4*X*(X/t)^d := by nlinarith
  linarith only [b, mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ((div_le_one hq).mpr htu)),
    mul_le_mul_of_nonneg_left a (show 0 ≤ 4*X by positivity)]


private lemma exclude {A B p q C W : ℝ} (hW : 1 ≤ W) (hc : 1 ≤ C)
    (hp : 0 ≤ p) (hpc : p ≤ C) (h : C ≤ 32*W*(q-p))
    (small : |A+B*p| < (|A|+|B|)/(1000*W))
    (other : |A+B*q| < (|A|+|B|)/(1000*W)) : False := by
  have hw : 0 < W := by linarith
  rw [lt_div_iff₀ (by positivity)] at small other
  have bound : |A| ≤ |A+B*p| + |B| *C := by
    calc
      _ = |A+B*p-B*p| := by rw [add_sub_cancel_right]
      _ ≤ |A+B*p| + |B*p| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hp]; gcongr
  have diff : |B| *(q-p) ≤ |A+B*q| + |A+B*p| := by
    calc
      _ ≤ |B| *|q-p| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = |A+B*q-(A+B*p)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith only [small,other,bound,mul_le_mul_of_nonneg_left h (abs_nonneg B),
    mul_le_mul_of_nonneg_left diff hw.le, mul_le_mul_of_nonneg_left hc (abs_nonneg B),
    mul_le_mul_of_nonneg_left hW (abs_nonneg (A+B*p)), abs_nonneg (A+B*q),abs_nonneg (A+B*p)]

private lemma across {X L t u A B : ℝ} {d r s : ℕ}
    (hX : 0 < X) (hL : 10 ≤ L) (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ 4*L)
    (ht : t ∈ Set.Icc X (X + X/L^100)) (hu : u ∈ Set.Icc X (X + X/L^100))
    (hrs : r < s) (hs : (s:ℝ) ≤ L)
    (h₁ : |A+B*((↑((d+r).choose d):ℝ)*(X/t)^d)| < (|A|+|B|)/(1000*L^124))
    (h₂ : |A+B*((↑((d+s).choose d):ℝ)*(X/u)^d)| < (|A|+|B|)/(1000*L^124)) : False := by
  have hl : 0 < L := by linarith
  have ht' := hX.trans_le ht.1
  have cp : (1:ℝ) ≤ ↑((d+r).choose d) := by
    exact_mod_cast (Nat.choose_pos (show d ≤ d+r by omega))
  have p := mul_le_mul_of_nonneg_left (slow hX hL hd' ht).2
    (show (0:ℝ) ≤ ↑((d+r).choose d) by positivity)
  rw [mul_one] at p
  apply exclude (one_le_pow₀ (by linarith)) cp (by positivity) p _ h₁ h₂
  have h : 1/(32*L^124) ≤ 1/(2*L) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [show L ≤ L^124 by simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ (124:ℕ) by decide)]
  have a : 1+1/(32*L^124) ≤ (1+1/L)*(1-1/L^2) := by
    apply (show 1+1/(32*L^124) ≤ 1+1/(2*L) by linarith).trans
    field_simp
    nlinarith
  have b := mul_le_mul (spacing hd hrs hL hs) (slow hX hL hd' hu).1
    (show 0 ≤ 1-1/L^2 by rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)
    (by positivity)
  have f := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ ↑((d+r).choose d) by positivity)
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at f
  rw [mul_comm (32*L^124), ← div_le_iff₀ (by positivity)]
  linarith only [p, b, f]


set_option maxHeartbeats 800000 in
private lemma exceptional {X L t u A B : ℝ} {d r s : ℕ}
    (hX : 0 < X) (hL : 10 ≤ L) (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ 4*L)
    (ht : t ∈ Set.Icc X (X + X/L^100)) (hu : u ∈ Set.Icc X (X + X/L^100))
    (hr : (r:ℝ) ≤ L) (hs : (s:ℝ) ≤ L)
    (h₁ : |A+B*((↑((d+r).choose d):ℝ)*(X/t)^d)| < (|A|+|B|)/(1000*L^124))
    (h₂ : |A+B*((↑((d+s).choose d):ℝ)*(X/u)^d)| < (|A|+|B|)/(1000*L^124)) :
    u - t < X/L^124 / 8 := by
  rcases lt_trichotomy r s with h|h|h
  · exact (across hX hL hd hd' ht hu h hs h₁ h₂).elim
  · subst s
    by_contra! h
    have hl : 0 < L := by linarith
    have htu : t ≤ u := by linarith [show 0 < X/L^124 / 8 by positivity]
    have hu' := hX.trans_le hu.1
    have cp : (1:ℝ) ≤ ↑((d+r).choose d) := by
      exact_mod_cast (Nat.choose_pos (show d ≤ d+r by omega))
    have p := mul_le_mul_of_nonneg_left (slow hX hL hd' hu).2
      (show (0:ℝ) ≤ ↑((d+r).choose d) by positivity)
    rw [mul_one] at p
    apply exclude (one_le_pow₀ (by linarith)) cp (by positivity) p _ h₂ h₁
    have b := h.trans (spatial hX hL hd hd' ht hu htu)
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)] at b
    have q : 1 ≤ 32*L^124*((X/t)^d - (X/u)^d) := by
      apply le_of_mul_le_mul_left _ hX
      linarith only [b]
    linarith only [mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ ↑((d+r).choose d) by positivity)]
  · exact (across hX hL hd hd' hu ht h hr h₂ h₁).elim


private lemma countMiddle (S : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (bounds : ∀ n ∈ S, a < n ∧ (n:ℝ) < b) : (S.card:ℝ) ≤ b - a + 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, card_empty, Nat.cast_zero]; linarith
  let m := S.min' h
  let n := S.max' h
  have sm : m ∈ S := min'_mem S h
  have sn : n ∈ S := max'_mem S h
  have hm : m ≤ n := min'_le _ _ sn
  have bound : S ⊆ Icc m n := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have eq := card_le_card bound
  rw [Nat.card_Icc] at eq
  have a' : (S.card:ℝ) ≤ ↑(n+1-m) := by exact_mod_cast eq
  rw [Nat.cast_sub (by omega : m ≤ n+1), Nat.cast_add, Nat.cast_one] at a'
  linarith [(bounds m sm).1, (bounds n sn).2]

set_option maxHeartbeats 600000 in
private lemma partitionSum (S : Finset ℕ) (f : ℕ → ℂ) (unit : ∀ i, ‖f i‖ ≤ 1)
    {W : ℝ} (hw : 4 ≤ W) (x : ℝ)
    (left : ‖∑ n ∈ S.filter (fun n : ℕ => (n:ℝ) ≤ x-W/8), f n‖ ≤ W / 4)
    (right : ‖∑ n ∈ S.filter (fun n : ℕ => x+W/8 ≤ (n:ℝ)), f n‖ ≤ W / 4) :
    ‖∑ n ∈ S, f n‖ ≤ W := by
  classical
  let P (n : ℕ) := (n:ℝ) ≤ x-W/8
  let Q (n : ℕ) := x+W/8 ≤ (n:ℝ)
  let T := S.filter fun n => ¬ P n
  have a : T.filter Q = S.filter Q := by
    ext i
    simp only [T, mem_filter, P, Q]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
  have b : ‖∑ n ∈ T.filter (fun n : ℕ => ¬ Q n), f n‖ ≤ W/2 := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i _ => unit i)).trans
    rw [sum_const, nsmul_eq_mul, mul_one]
    have cap := countMiddle (T.filter fun n => ¬ Q n)
      (show x-W/8 ≤ x+W/8 by linarith) (by
        intro n hn
        simp only [T, mem_filter, P, Q, not_le] at hn
        exact ⟨hn.1.2, hn.2⟩)
    linarith
  rw [← sum_filter_add_sum_filter_not S P]
  apply (norm_add_le _ _).trans
  change _ + ‖∑ n ∈ T, f n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not T Q, a]
  apply (add_le_add left (norm_add_le _ _)).trans
  change W / 4 + (‖∑ n ∈ S.filter (fun n : ℕ => x+W/8 ≤ (n:ℝ)), f n‖ + _) ≤ _
  linarith


private lemma normalized (X A B : ℝ) (d r : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => A+B*((↑((d+r).choose d):ℝ)*(X/z)^d))
      (((r:ℝ)+1) * ((A+B*((↑((d+r).choose d):ℝ)*(X/t)^d)) -
        (A+B*((↑((d+(r+1)).choose d):ℝ)*(X/t)^d))) / t) t := by
  have v := ((hasDerivAt_const t (X^d)).div ((hasDerivAt_id' t).pow d)
    (pow_ne_zero _ ht.ne'))
  have q : HasDerivAt (fun z : ℝ => (X/z)^d) (-(d:ℝ) * (X/t)^d / t) t := by
    simp only [div_pow]
    convert v using 1 <;> try rfl
    simp only [Pi.pow_apply]
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      field_simp
      ring
  convert (((q.const_mul (↑((d+r).choose d):ℝ)).const_mul B).const_add A) using 1 <;> try rfl
  have cr := recurrence d r
  field_simp
  linear_combination -B * (X/t)^d * cr

private lemma enough : ∀ᶠ X : ℝ in atTop, 4 ≤ X/(log X)^124 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (↑(124:ℕ)) (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1/4 by norm_num)] with X hx h
  have hp := Real.log_pos hx
  have hX : 0 < X := by linarith
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_pos (pow_pos hp _), abs_of_pos hX] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma recover {X t : ℝ} (hX : 0 < X) (ht : 0 < t) (a b : ℝ) (d : ℕ) :
    a/t + b/t^(d+1) = X/t * (a/X + b/X^(d+1) * ((↑((d+0).choose d):ℝ)*(X/t)^d)) := by
  simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, div_pow, pow_succ]
  field_simp

/-- Fixed-order range, for example use the fifth derivative. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ F : ℝ, X^((1:ℝ)/5) ≤ F → F < X^4 →
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (4*log X)^((19:ℝ)/40) →
    ∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
    (∀ t : ℝ, 0 < t → f t = X/t * g 0 t) →
    (∀ r : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (g r) (((r:ℝ)+1) * (g r t - g (r+1) t) / t) t) →
    ∀ u ∈ Set.Icc X (X + X/(log X)^100), ∀ σ c : ℝ,
    (∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ log X → ∀ t ∈ Set.Icc X u, σ*t ≤ c →
      F/(1000*(log X)^124) ≤ |g r t| ∧ |g r t| ≤ (↑((d+r).choose d):ℝ)*F) →
    ‖∑ n ∈ ((Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n:ℝ) ≤ u)).filter
        (fun n : ℕ => σ*(n:ℝ) ≤ c),
      Complex.exp (2 * (π : ℂ) * Complex.I * ((f n : ℝ) : ℂ))‖ ≤ X/(log X)^124 / 4

/-- Growing-order range for the Vinogradov estimate. -/
def H2 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ F : ℝ, X^4 ≤ F → F ≤ 3 * exp ((4*log X)^((59:ℝ)/40)) →
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (4*log X)^((19:ℝ)/40) →
    ∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
    (∀ t : ℝ, 0 < t → f t = X/t * g 0 t) →
    (∀ r : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (g r) (((r:ℝ)+1) * (g r t - g (r+1) t) / t) t) →
    ∀ u ∈ Set.Icc X (X + X/(log X)^100), ∀ σ c : ℝ,
    (∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ log X → ∀ t ∈ Set.Icc X u, σ*t ≤ c →
      F/(1000*(log X)^124) ≤ |g r t| ∧ |g r t| ≤ (↑((d+r).choose d):ℝ)*F) →
    ‖∑ n ∈ ((Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n:ℝ) ≤ u)).filter
        (fun n : ℕ => σ*(n:ℝ) ≤ c),
      Complex.exp (2 * (π : ℂ) * Complex.I * ((f n : ℝ) : ℂ))‖ ≤ X/(log X)^124 / 4


set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1_H2_R1.H2 := by
  intro low high
  filter_upwards [low, high, enough, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))] with X lo hi room hX hL
  intro a b ha hb j hj hj' hF u hu
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hd : 1 ≤ d := by omega
  have hd₀ : (d:ℝ) ≤ (4*log X)^((19:ℝ)/40) := by push_cast at hj'; linarith
  have hd' : (d:ℝ) ≤ 4*log X := by
    apply hd₀.trans
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 4*log X by linarith)
      (show (19:ℝ)/40 ≤ 1 by norm_num)
  have xp : 0 < X := by linarith
  let A := a/X
  let B := b/X^(d+1)
  let F := |A|+|B|
  let g (r : ℕ) (t : ℝ) := A+B*((↑((d+r).choose d):ℝ)*(X/t)^d)
  let f (t : ℝ) := a/t + b/t^(d+1)
  let S := (Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n:ℝ) ≤ u)
  let z (n : ℕ) := Complex.exp (2 * (π : ℂ) * Complex.I * ((f n : ℝ) : ℂ))
  let W := X/(log X)^124
  have eqF : F = |a| / X + |b| / X^(d+1) := by
    simp only [F,A,B,abs_div,abs_of_pos xp,abs_of_pos (pow_pos xp _)]
  have cap : F ≤ 3 * exp ((4*log X)^((59:ℝ)/40)) := by
    rw [eqF]
    linarith [div_le_self (abs_nonneg a) hX.le,
      div_le_self (abs_nonneg b) (show 1 ≤ X^(d+1) from one_le_pow₀ hX.le)]
  have normed : ∀ t : ℝ, 0 < t → f t = X/t * g 0 t :=
    fun t ht => recover xp ht a b d
  have recu : ∀ r : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (g r) (((r:ℝ)+1)*(g r t - g (r+1) t)/t) t :=
    fun r _ ht => normalized X A B d r ht
  have applyTest := if h : F < X^4 then
      lo F (by rw [eqF]; exact hF) h d hd hd₀ f g normed recu u hu
    else hi F (le_of_not_gt h) cap d hd hd₀ f g normed recu u hu
  have into : ∀ t ∈ Set.Icc X u, t ∈ Set.Icc X (X+X/(log X)^100) :=
    fun t ht => ⟨ht.1,ht.2.trans hu.2⟩
  let bad (t : ℝ) := ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ log X ∧ |g r t| < F/(1000*(log X)^124)
  have clean : ∀ σ c : ℝ, (∀ t ∈ Set.Icc X u, σ*t ≤ c → ¬ bad t) →
      ‖∑ n ∈ S.filter (fun n : ℕ => σ*(n:ℝ) ≤ c), z n‖ ≤ W/4 := by
    intro σ c ok
    apply applyTest σ c
    intro r hr hr' t ht hc
    refine ⟨le_of_not_gt (fun h => ok t ht hc ⟨r,hr,hr',h⟩), ?_⟩
    have cp : (1:ℝ) ≤ ↑((d+r).choose d) := by
      exact_mod_cast (Nat.choose_pos (show d ≤ d+r by omega))
    have tp := xp.trans_le ht.1
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (↑((d+r).choose d):ℝ)*(X/t)^d by positivity)]
    unfold F
    linarith only [mul_le_mul_of_nonneg_right cp (abs_nonneg A),
      mul_le_mul_of_nonneg_left (slow xp hL hd' (into t ht)).2
        (show 0 ≤ |B| * (↑((d+r).choose d):ℝ) by positivity)]
  have diam : ∀ t ∈ Set.Icc X u, bad t → ∀ v ∈ Set.Icc X u, bad v → v-t < W/8 := by
    rintro t ht ⟨r,_,hr,h₁⟩ v hv ⟨s,_,hs,h₂⟩
    exact exceptional xp hL hd hd' (into t ht) (into v hv) hr hs h₁ h₂
  change ‖∑ n ∈ S, z n‖ ≤ W
  by_cases h : ∃ t ∈ Set.Icc X u, bad t
  · obtain ⟨x,hx,bx⟩ := h
    apply partitionSum S z _ room x
    · simpa only [one_mul] using clean 1 (x-W/8) (by
        intro t ht cut bt
        linarith [diam t ht bt x hx bx])
    · have h := clean (-1) (-(x+W/8)) (by
        intro t ht cut bt
        linarith [diam x hx bx t ht bt])
      simpa only [neg_one_mul, neg_le_neg_iff] using h
    · intro i
      simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · have h' := clean 0 0 (fun t ht _ bt => h ⟨t,ht,bt⟩)
    simp only [zero_mul, le_refl, filter_true] at h'
    change 4 ≤ W at room
    linarith

end OMA.R_Singmaster_singmaster_R1_H2_R1_H2_R1
