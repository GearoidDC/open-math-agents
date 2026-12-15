import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

-- Step BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.H1
-- Credit: @GearoidDC (registry adaptation and specialization)
-- SPDX-License-Identifier: Apache-2.0
/-
Known-result formalisation. Split the disjunction. Use OpenAI no_second in the ramified case and no_334 on the signed half-sum and half-difference otherwise.
Reduction by @njridings (Gemini of the Forge / Antigravity), https://github.com/lefttosolve2/open-math-agents/pull/252213
Reduction source at 8e2dbebda1d8c6b986349b74209bcc7e4f74a6ce, reductions/BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.lean

The descent and Lean proofs below are due to OpenAI (openai/math, internal model),
family 385, accompanying “Beal’s conjecture and primes of order three” (14 December 2026).
Source revision d8a83e95f2784780115951f4e26343f0de305676
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Eisenstein
Files: Basic.lean, TwoCube.lean, Descent334.lean, Case334.lean.
Modified for this file by GearoidDC with Codex. The assigned reduction imports Mathlib.
Project imports and module visibility directives were removed, spacing normalized,
module docstrings converted to comments and the quartic specialisation added. Original notices retained below.
Apache License, Version 2.0 (see LICENSE and https://www.apache.org/licenses/LICENSE-2.0).
Prior work on signature (3,3,4) by Nils Bruin, “On powers as sums of two cubes”.
Mathlib's not_fermat_42 is from Mathlib/NumberTheory/FLT/Four.lean
by Paul van Wamelen (2020), mathlib4 revision 0df444a360eaa60ab8c11dca51a86af692955474.
-/

-- Adapted from OpenAI, Basic.lean
/-
# Eisenstein integers

Realized as `QuadraticAlgebra ℤ (-1) (-1)`, for elementary descents.
We supply a Euclidean domain structure (in particular PID, UFD)
and describe the units. Compare the Gaussian instance and the more general
number field PID results in Mathlib.
-/

namespace OAI.NumberTheory.Beal

/-- The Eisenstein integers in basis `1, ω` where `ω ^ 2 + ω + 1 = 0`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

namespace Eisenstein

open QuadraticAlgebra

variable {z : Eisenstein}

/-- The element `1 + 2ω`, squaring to `-3`. -/
def sqrtm3 : Eisenstein := ⟨1, 2⟩

theorem sqrtm3_sq : sqrtm3 ^ 2 = -3 := by decide
theorem sqrtm3_ne_zero : sqrtm3 ≠ 0 := by decide
theorem sqrtm3_norm : sqrtm3.norm = 3 := by decide
theorem sqrtm3_star : star sqrtm3 = - sqrtm3 := by decide
theorem omega_cube : (ω : Eisenstein) ^ 3 = 1 := by decide
theorem omega_sq : (ω : Eisenstein) ^ 2 = -1 - ω := by decide

theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  rw [norm_def]
  nlinarith [sq_nonneg (z.re - z.im)]

theorem norm_pos (hz : z ≠ 0) : 0 < z.norm := by
  contrapose! hz
  rw [norm_def] at hz
  have h : z.re ^ 2 + z.im ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im)]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
  exact QuadraticAlgebra.ext h.1 h.2

theorem cast_norm (z : Eisenstein) : (z.norm : Eisenstein) = z * star z :=
  z.algebraMap_norm_eq_mul_star

/-- Coordinatewise floor division of `a * star b` by the norm of `b`. -/
def quo (a b : Eisenstein) : Eisenstein :=
  ⟨(a * star b).re / b.norm, (a * star b).im / b.norm⟩

theorem rem_lt (a b : Eisenstein) (hb : b ≠ 0) :
    (a - b * quo a b).norm < b.norm := by
  have hp := norm_pos hb
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_lhs => rhs; rw [← norm_star b]
  rw [← map_mul]
  have hre : (a - b * quo a b) * star b =
      ⟨(a * star b).re % b.norm, (a * star b).im % b.norm⟩ := by
    rw [sub_mul, mul_right_comm, ← cast_norm]
    ext <;> simp [quo, Int.emod_def]
  rw [hre, norm_def]
  generalize a * star b = u
  change u.re % b.norm * _ + -1 * _ * _ - -1 * _ * _ < _
  have hl := Int.emod_nonneg u.re hp.ne'
  have hr := Int.emod_nonneg u.im hp.ne'
  have hlo := Int.emod_lt_of_pos u.re hp
  have hro := Int.emod_lt_of_pos u.im hp
  rcases le_total (u.re % b.norm) (u.im % b.norm) with h|h <;> nlinarith

instance : EuclideanDomain Eisenstein where
  quotient := quo
  quotient_zero _ := by simp [quo]; rfl
  remainder a b := a - b * quo a b
  quotient_mul_add_remainder_eq _ _ := by abel
  r a b := a.norm.toNat < b.norm.toNat
  r_wellFounded := (measure _).wf
  remainder_lt a b hb := (Int.toNat_lt_toNat (norm_pos hb)).mpr (rem_lt a b hb)
  mul_left_not_lt a b hb := by
    rw [map_mul, not_lt]
    exact Int.toNat_le_toNat (by nlinarith [norm_nonneg a, norm_pos hb])

theorem isUnit_iff : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg z
  omega

theorem unit_cases (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [isUnit_iff, norm_def] at hz
  change x*x + -1*x*y - -1*y*y = 1 at hz
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  interval_cases x <;> interval_cases y <;> revert hz <;> decide

theorem unit_cube (hz : IsUnit z) : z ^ 3 = 1 ∨ z ^ 3 = -1 := by
  rcases unit_cases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem omega_unit : IsUnit (ω : Eisenstein) := isUnit_iff.mpr (by decide)

end Eisenstein
end OAI.NumberTheory.Beal

-- Adapted from OpenAI, TwoCube.lean
namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra

theorem coprime_coord {α : Eisenstein} (h : IsCoprime α (star α)) :
    IsCoprime α.re α.im := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re + b.re, -a.im - b.re + b.im, ?_⟩
  have h' := congrArg re h
  simp only [re_add, re_mul, re_star, im_star, re_one] at h'
  linear_combination h'

variable {x y z : ℤ} {n : ℕ}

private theorem p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

/-- The cube pair gives an Eisenstein integer α, after removing possible
common factor `sqrtm3`. We place ω on both sides of the pair to simplify trace. -/
theorem pair (hc : IsCoprime x y) :
    ∃ e : ℕ, ∃ α : Eisenstein, e ≤ 1 ∧ (e = 1 ↔ 3 ∣ x+y) ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * α ∧
      IsCoprime α.norm (x+y) ∧ IsCoprime α.norm 3 := by
  have hx : IsCoprime x (x+y) := by simpa [add_comm] using hc.add_mul_left_right 1
  have hy : IsCoprime y (x+y) := by simpa using hc.symm.add_mul_left_right 1
  by_cases hd : 3 ∣ x+y
  · obtain ⟨k,hk⟩ := hd
    obtain rfl : x = 3*k-y := by omega
    let α : Eisenstein := ⟨2*k-y,k⟩
    have hα : IsCoprime α.norm (3*k-y+y) := by
      rw [show α.norm = -((3*k-y)*y) + (3*k-y+y)*k by simp only [α,norm_def]; ring]
      exact (hx.mul_left hy).neg_left.add_mul_left_left k
    refine ⟨1,α,le_rfl,by simp [hk], ?_, hα, hα.of_isCoprime_of_dvd_right ⟨k,hk⟩⟩
    ext <;> simp [sqrtm3, sq, α] <;> ring
  refine ⟨0,ω * (x : Eisenstein) + ω^2 * (y : Eisenstein),by decide, by simp [hd], by simp, ?_⟩
  have hc3 := p3.coprime_iff_not_dvd.mpr hd
  have he : (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm =
      -(3*(x*y)) + (x+y)*(x+y) := by simp [norm_def,sq]; ring
  rw [he]
  refine ⟨(hc3.mul_left (hx.mul_left hy)).neg_left.add_mul_left_left _, ?_⟩
  rw [add_comm, ← mul_neg]
  exact (hc3.symm.mul_left hc3.symm).add_mul_left_left _

private theorem unit_absorb (hn : ¬3 ∣ n) {u : Eisenstein} (hu : IsUnit u) :
    ∃ v : Eisenstein, u = v ^ n ∨ u = -(v ^ n) := by
  have hsq : (n*n)%3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;> rw [h]
  refine ⟨u^n, ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, n*n = 1 + 3*k := ⟨n*n/3, by omega⟩
  rw [← pow_mul, hk, pow_add, pow_one, pow_mul]
  rcases unit_cube hu with h|h
  · simp [h]
  rcases Nat.even_or_odd k with he|ho
  · simp [h, he.neg_one_pow]
  · simp [h, ho.neg_one_pow]

theorem absorb (hn : ¬3 ∣ n) {u α : Eisenstein}
    (h : Associated (u ^ n) α) :
    ∃ β : Eisenstein, α = β ^ n ∨ (¬Odd n ∧ α = -(β ^ n)) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v,hv|hv⟩ := unit_absorb hn w.isUnit
  · exact ⟨u*v, Or.inl (by rw [mul_pow,hv])⟩
  rw [hv, mul_neg, ← mul_pow]
  by_cases ho : Odd n
  · exact ⟨-(u*v), Or.inl (by rw [ho.neg_pow])⟩
  · exact ⟨u*v, Or.inr ⟨ho,rfl⟩⟩

/-- Coprimality against the conjugate follows by testing the trace. -/
theorem pair_coprime {d α : Eisenstein}
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = d * α)
    (hc : IsCoprime α.norm (x+y)) : IsCoprime α (star α) := by
  have hc' : IsCoprime (α.norm : Eisenstein) ((x+y : ℤ) : Eisenstein) :=
    hc.map (Int.castRingHom Eisenstein)
  have ht : star d * star α + d * α = -((x+y : ℤ) : Eisenstein) := by
    rw [← star_mul', ← he]
    ext <;> simp [sq] <;> ring
  rw [cast_norm] at hc'
  have hn := hc'.of_mul_left_left.neg_right
  rw [← ht] at hn
  exact hn.of_add_mul_right_right.of_mul_right_right

private theorem splitElem {α : Eisenstein} {t : ℤ}
    (hc : IsCoprime α (star α)) (ht : IsCoprime α.norm t)
    (hn : ¬3 ∣ n) (he : α.norm * t = z ^ n) :
    ∃ β : Eisenstein,
      (α = β^n ∨ (¬Odd n ∧ α = -(β^n))) ∧
      IsCoprime β (star β) := by
  have he' := congrArg (Int.cast (R := Eisenstein)) he
  rw [Int.cast_mul, Int.cast_pow, cast_norm, mul_assoc] at he'
  have ht' : IsCoprime (α.norm : Eisenstein) (t : Eisenstein) :=
    ht.map (Int.castRingHom Eisenstein)
  rw [cast_norm] at ht'
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (hc.mul_right ht'.of_mul_left_left) he'
  obtain ⟨β,hβ⟩ := absorb hn hu
  obtain ⟨k,rfl⟩ : β ∣ α := by
    have hd : β ∣ β^n := dvd_pow_self _ (by omega)
    rcases hβ with rfl | ⟨_,rfl⟩
    · exact hd
    · exact dvd_neg.mpr hd
  rw [star_mul'] at hc
  exact ⟨β,hβ,hc.of_mul_left_left.of_mul_right_left⟩

structure SplitData (x y z : ℤ) (n e : ℕ)
    (s : ℤ) (β : Eisenstein) : Prop where
  e_le : e ≤ 1
  e_sum : e = 1 ↔ 3 ∣ x+y
  e_z : e = 1 ↔ 3 ∣ z
  sum_eq : x+y = 3^(e*(n-1))*s^n
  norm_eq : x^2 - x*y + y^2 = 3^e * β.norm^n
  z_eq : z = 3^e * s * β.norm
  s_pos : 0 < s
  norm_pos : 0 < β.norm
  coprime : IsCoprime β (star β)
  coprime_three : IsCoprime β.norm 3
  coprime_sum : IsCoprime β.norm (x+y)

private theorem splitRest {w : ℤ} {e : ℕ}
    (hn : n ≠ 0) (hz : 0 < z) (hw : 0 ≤ w)
    (he : e ≤ 1) (h : w ^ n * (3^e * (x+y)) = z ^ n) :
    0 < w ∧ ∃ s : ℤ, 0 < s ∧ z = 3^e * s * w ∧
      x+y = 3^(e*(n-1))*s^n := by
  obtain ⟨k,rfl⟩ : w ∣ z := (Int.pow_dvd_pow_iff hn).mp ⟨_,h.symm⟩
  have hk : 0 < k := pos_of_mul_pos_right hz hw
  have hw' : 0 < w := pos_of_mul_pos_left hz hk.le
  rw [mul_pow] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hw'.ne') h
  obtain ⟨s,rfl⟩ : (3:ℤ)^e ∣ k := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [pow_one] at h' ⊢
      exact p3.dvd_of_dvd_pow ⟨_, h'.symm⟩
  have hp : 0 < (3:ℤ)^e := pow_pos (by decide) _
  refine ⟨hw',s,pos_of_mul_pos_right hk hp.le, mul_comm .., ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [h',mul_pow,pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem three_z (hn : n ≠ 0) (he : x^3+y^3 = z^n) :
    3 ∣ x+y ↔ 3 ∣ z := by
  have h : (x+y)^3 = z^n + 3*(x*y*(x+y)) := by rw [← he]; ring
  rw [← p3.dvd_pow_iff_dvd hn (a := z),
    ← p3.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h, dvd_add_left (dvd_mul_right ..)]

/-- Eisenstein power factorization for a primitive two-cube solution, up to sign. -/
theorem split_pm (hn : ¬3 ∣ n) (hc : IsCoprime x y) (hz : 0 < z)
    (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n ∨
        (¬Odd n ∧ ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(sqrtm3^e * β^n))) := by
  obtain ⟨e,α,he1,hes,hα,hs,h3⟩ := pair hc
  have hq : x^2 - x*y + y^2 = 3^e * α.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq]; ring
      _ = _ := by rw [hα,map_mul,map_pow,sqrtm3_norm]
  have hp : α.norm * (3^e * (x+y)) = z^n := by
    rw [← he, ← mul_assoc, mul_comm α.norm, ← hq]; ring
  obtain ⟨β,hβ,hcβ⟩ :=
    splitElem (pair_coprime hα hs) (h3.pow_right.mul_right hs) hn hp
  have hn0 : n ≠ 0 := by omega
  have ht : α.norm = β.norm ^ n := by
    rcases hβ with rfl | ⟨_,rfl⟩ <;> simp
  rw [ht] at hq hp hs h3
  obtain ⟨hw,s,hsp,hze,hse⟩ := splitRest hn0 hz (norm_nonneg _) he1 hp
  refine ⟨e,s,β,⟨he1,hes,hes.trans (three_z hn0 he),hse,hq,hze,hsp,hw,hcβ,
    h3.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0),
    hs.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0)⟩, ?_⟩
  rcases hβ with rfl | ⟨hno,rfl⟩
  · exact Or.inl hα
  · exact Or.inr ⟨hno, hα.trans (mul_neg ..)⟩

/-- Eisenstein power factorization for a primitive two-cube solution,
for odd exponent coprime to 3. -/
theorem split (hn : ¬3 ∣ n) (ho : Odd n) (hc : IsCoprime x y)
    (hz : 0 < z) (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n := by
  obtain ⟨e,s,β,hd,h|⟨hno,_⟩⟩ := split_pm hn hc hz he
  · exact ⟨e,s,β,hd,h⟩
  · exact (hno ho).elim

end OAI.NumberTheory.Beal.Eisenstein

-- Adapted from OpenAI, Descent334.lean
/-
Compare Mathlib.Data.Nat.Prime.Int.
The proofs that 2 and 3 are prime also occur in this module.

Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/

/-
# An elementary descent for the (3,3,4) case

The trick (for `3 ∣ z` in `x^3+y^3=z^4`) is to descend on primitive pairs `X,Y`
whose sum is a square and product has shape `±4^k * 243 * b^8`.

* Orient so `3 ∤ X`. Then `X = 4^j * a^8`, sign fixed by squares mod 3.
* Looking mod 32 forces the sum odd and `8 ∤ X`. Hence `j ≤ 1`.
* Factor `-Y` as `(r+w)(r-w)` where `r^2 = X` and `w^2 = X+Y`.
  Divide both factors by 2 if both even.
  This produces a new primitive pair with square sum and **strictly**
  smaller absolute product of the same shape.
-/

namespace OAI.NumberTheory.Beal.Eisenstein.Descent334

private theorem two : Prime (2:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_two
private theorem three : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

variable {x y c : ℤ}

private theorem cop_other {p : ℤ} (hp : Prime p) (hc : IsCoprime x y)
    (hn : ¬IsCoprime p x) : IsCoprime p y := by
  rw [hp.coprime_iff_not_dvd, not_not] at hn
  exact hc.of_isCoprime_of_dvd_left hn

private def Shape (c x : ℤ) : Prop :=
  ∃ k : ℕ, ∃ t : ℤ, Associated x (4^k * (c * t^8))

private theorem Shape.dvd (h : Shape c x) : c ∣ x := by
  obtain ⟨_,_,h⟩ := h
  exact h.dvd_iff_dvd_right.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

private theorem Shape.neg (h : Shape c x) : Shape c (-x) := by
  obtain ⟨k,t,h⟩ := h
  exact ⟨k,t,(Int.associated_iff_natAbs.mpr (Int.natAbs_neg _)).trans h⟩

private theorem Shape.divFour (h : Shape 243 (4*x)) : Shape 243 x := by
  obtain ⟨_|k,t,h⟩ := h
  · rw [pow_zero, one_mul] at h
    have hd : (2:ℤ) ∣ 243 * t^8 := h.dvd_iff_dvd_right.mp (by omega)
    obtain ⟨b,rfl⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd hd).resolve_left (by decide))
    rw [show 243 * (2*b)^8 = 4*(4^3 * (243*b^8)) by ring] at h
    exact ⟨3,b,h.of_mul_left (Associated.refl _) (by decide)⟩
  · rw [pow_succ', mul_assoc] at h
    exact ⟨k,t,h.of_mul_left (Associated.refl _) (by decide)⟩

private theorem Shape.mul_const (h : Shape 1 y) : Shape c (c*y) := by
  obtain ⟨k,t,h⟩ := h
  refine ⟨k,t,?_⟩
  rw [mul_left_comm]
  rw [one_mul] at h
  exact h.mul_left _

private theorem Shape.splitRight (hc : IsCoprime x y) (ho : IsCoprime 2 x)
    {k : ℕ} {t : ℤ} (h : Associated (x*y) (4^k * t^8)) :
    Shape 1 x ∧ Shape 1 y := by
  have hc' : IsCoprime (4^k) x := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact ho.pow_left.pow_left
  obtain ⟨b,rfl⟩ := hc'.dvd_of_dvd_mul_left (h.dvd_iff_dvd_right.mpr (dvd_mul_right ..))
  rw [mul_left_comm] at h
  have hs := (h.of_mul_left (Associated.refl _) (pow_ne_zero _ (by decide))).symm
  have hc'' := hc.of_mul_right_right
  obtain ⟨s,hsx⟩ := exists_associated_pow_of_associated_pow_mul hc'' hs
  rw [mul_comm x] at hs
  obtain ⟨v,hvb⟩ := exists_associated_pow_of_associated_pow_mul hc''.symm hs
  exact ⟨⟨0,s,by simpa using hsx.symm⟩, ⟨k,v,by rw [one_mul]; exact hvb.symm.mul_left _⟩⟩

private theorem Shape.split (hc : IsCoprime x y) (hx : IsCoprime 3 x)
    (h : Shape 243 (x*y)) : Shape 1 x ∧ Shape 243 y := by
  have hx' : IsCoprime 243 x := by
    rw [show (243:ℤ) = 3^5 by decide]
    exact hx.pow_left
  obtain ⟨b,rfl⟩ := hx'.dvd_of_dvd_mul_left h.dvd
  obtain ⟨k,t,h⟩ := h
  rw [mul_left_comm, mul_left_comm (4^k)] at h
  have h' := h.of_mul_left (Associated.refl _) (by decide)
  have hc' := hc.of_mul_right_right
  obtain ⟨h1,h2⟩ : Shape 1 x ∧ Shape 1 b := by
    by_cases ho : IsCoprime 2 x
    · exact Shape.splitRight hc' ho h'
    rw [mul_comm x] at h'
    exact (Shape.splitRight hc'.symm (cop_other two hc' ho) h').symm
  exact ⟨h1,h2.mul_const⟩

private theorem Shape.small (h : Shape c x) (h8 : ¬8 ∣ x) :
    ∃ d t : ℤ, t%2 = 1 ∧ (d=1 ∨ d=4) ∧ Associated x (d * (c * t^8)) := by
  obtain ⟨k,t,h⟩ := h
  rw [h.dvd_iff_dvd_right] at h8
  refine ⟨_,t,?_,?_,h⟩
  · by_contra hn
    obtain ⟨u,rfl⟩ : 2 ∣ t := by omega
    exact h8 ⟨4^k*(c*(32*u^8)), by ring⟩
  · match k with
    | 0 | 1 => decide
    | k+2 => exact (h8 ⟨2*4^k*(c*t^8), by ring⟩).elim

private theorem powMod (x m : ℤ) (n : ℕ) : x^n % m = (x%m)^n % m :=
  Int.ModEq.pow n (Int.emod_emod x m).symm

private theorem odd_eighth (ho : x%2 = 1) : x^8%32 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg x (by decide : (32:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 32)
  have hh : x%32%2 = 1 := by omega
  generalize x%32 = r at h0 h1 hh ⊢
  interval_cases r <;> revert hh <;> decide

private theorem Shape.mod32 (h : Shape c x) (ho : x%2 = 1) :
    x%32 = c%32 ∨ x%32 = (-c)%32 := by
  obtain ⟨_,t,ht,rfl|rfl,h⟩ := h.small (by omega)
  · rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at h
    rcases h with rfl|rfl
    · left; rw [Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
    · right; rw [← neg_mul,Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
  · have : 4 ∣ x := h.dvd_iff_dvd_right.mpr (dvd_mul_right ..)
    omega

variable {w : ℤ}

private theorem not_both_odd (hx : Shape 1 x) (hy : Shape 243 y) (hs : x+y = w^2)
    (hxo : x%2 = 1) (hyo : y%2 = 1) : False := by
  have h := congrArg (·%32) hs
  rw [Int.add_emod, powMod] at h
  have check : ∀ r : Fin 32,
      let s := (r.val : ℤ)^2%32
      20 ≠ s ∧ 14 ≠ s ∧ 18 ≠ s ∧ 12 ≠ s := by decide
  let r : Fin 32 := ⟨(w%32).toNat, by omega⟩
  specialize check r
  have hr : (r.val : ℤ) = w%32 := Int.toNat_of_nonneg (by omega)
  rw [hr] at check
  rcases hx.mod32 hxo with h1 | h1 <;> rcases hy.mod32 hyo with h2|h2 <;>
    rw [h1,h2] at h
  · exact check.1 h
  · exact check.2.1 h
  · exact check.2.2.1 h
  · exact check.2.2.2 h

private theorem odd_or (hc : IsCoprime x y) : x%2 = 1 ∨ y%2 = 1 := by
  by_cases hd : IsCoprime 2 x
  · rw [two.coprime_iff_not_dvd] at hd; omega
  · have hd' := cop_other two hc hd
    rw [two.coprime_iff_not_dvd] at hd'; omega

theorem sq_three (w : ℤ) : w^2%3 = 0 ∨ w^2%3 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
  generalize w%3 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem sq_eight (w : ℤ) : w^2%8 = 0 ∨ w^2%8 = 1 ∨ w^2%8 = 4 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 8)
  generalize w%8 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem classify (hc : IsCoprime x y) (hs : x+y = w^2)
    (hx3 : IsCoprime 3 x) (hx : Shape 1 x) (hy : Shape 243 y) :
    w%2 = 1 ∧ ∃ t : ℤ, t%2 = 1 ∧ (x = t^8 ∨ x = 4 * t^8) := by
  have ho := odd_or hc
  constructor
  · have hn := not_both_odd hx hy hs
    have hw : ¬ 2 ∣ w^2 := by
      intro hd
      exact hn (by omega) (by omega)
    rw [two.dvd_pow_iff_dvd (by decide)] at hw
    omega
  have h8 : ¬8 ∣ x := by
    intro hd
    have hy' := hy.mod32 (by omega)
    have hw := sq_eight w
    omega
  obtain ⟨d,t,ht,hd,ha⟩ := hx.small h8
  rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at ha
  refine ⟨t,ht,?_⟩
  have hx' : x%3 = 1 := by
    rw [three.coprime_iff_not_dvd] at hx3
    have hd' : 3 ∣ y := dvd_trans (by decide) hy.dvd
    have hw := sq_three w
    omega
  have h4 := sq_three (t^4)
  rw [← pow_mul] at h4
  change t^8%3 = 0 ∨ t^8%3 = 1 at h4
  rcases hd with rfl|rfl <;> omega

private structure Pair (x y : ℤ) : Prop where
  ne : x*y ≠ 0
  cop : IsCoprime (x+y) (x*y)
  shape : Shape 243 (x*y)
  sum_sq : ∃ w : ℤ, x+y = w^2

private theorem Pair.swap (h : Pair x y) : Pair y x := by
  constructor
  · rw [mul_comm]; exact h.ne
  · rw [add_comm,mul_comm]; exact h.cop
  · rw [mul_comm]; exact h.shape
  · simpa [add_comm] using h.sum_sq

private theorem Pair.coprime (h : Pair x y) : IsCoprime x y := by
  have h' : IsCoprime x (y+x*1) := by simpa [add_comm] using h.cop.of_mul_right_left.symm
  exact h'.of_add_mul_left_right

private theorem smaller_oriented (h : Pair x y) (h3 : IsCoprime 3 x) :
    ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
  obtain ⟨w,hs⟩ := h.sum_sq
  have hc := h.coprime
  have hx0 := left_ne_zero_of_mul h.ne
  have hy0 := right_ne_zero_of_mul h.ne
  obtain ⟨hx,hy⟩ := Shape.split hc h3 h.shape
  obtain ⟨hw,t,ht,hx'|hx'⟩ := classify hc hs h3 hx hy
  · have ho : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨a,ha⟩ : 2 ∣ t^4 + w := by omega
    obtain ⟨b,hb⟩ : 2 ∣ t^4 - w := by omega
    have hab : -y = 4*(a*b) := by
      calc
        _ = (t^4+w)*(t^4-w) := by rw [hx'] at hs; linear_combination -hs
        _ = _ := by rw [ha,hb]; ring
    have hs' : a+b = t^4 := by omega
    have hyabs : y.natAbs = 4*(a*b).natAbs := by rw [← Int.natAbs_neg y,hab,Int.natAbs_mul]; rfl
    refine ⟨a,b,lt_of_lt_of_le (b := y.natAbs) (by omega) ?_, ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hd : a+b ∣ x := ⟨t^4, by rw [hs',hx']; ring⟩
      have hcp := (hc.of_isCoprime_of_dvd_left hd).neg_right
      rw [hab] at hcp
      exact hcp.of_mul_right_right
    · exact Shape.divFour (hab ▸ hy.neg)
    · exact ⟨t^2, by rw [hs']; ring⟩
  · let a := 2*t^4 + w
    let b := 2*t^4 - w
    have hab : a*b = -y := by
      dsimp [a,b]
      rw [hx'] at hs
      linear_combination hs
    have hd : a+b ∣ x := ⟨t^4, by rw [hx']; dsimp [a,b]; ring⟩
    refine ⟨a,b,?_,⟨?_, ?_, ?_, 2*t^2, by dsimp [a,b]; ring⟩⟩
    · rw [hab, Int.natAbs_neg, Int.natAbs_mul, lt_mul_iff_one_lt_left (by omega)]
      omega
    · rwa [hab, neg_ne_zero]
    · rw [hab]; exact (hc.of_isCoprime_of_dvd_left hd).neg_right
    · rw [hab]; exact hy.neg

private theorem impossible (h : Pair x y) : False := by
  induction hm : (x*y).natAbs using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨a,b,lt,hab⟩ : ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
      by_cases h3 : IsCoprime 3 x
      · exact smaller_oriented h h3
      rw [mul_comm x]
      exact smaller_oriented h.swap (cop_other three h.coprime h3)
    rw [hm] at lt
    exact ih _ lt hab rfl

private theorem two_mod_four {d : ℤ} (h : d^2%8 = 4) : d%4 = 2 := by
  rw [powMod] at h
  rw [show d%4 = d%8%4 by omega]
  have h0 := Int.emod_nonneg d (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 8)
  generalize d%8 = r at h0 h1 h ⊢
  interval_cases r <;> revert h <;> decide

/-- An impossibility used for the second case of `x^3+y^3=z^4`. -/
theorem no_second {t s d : ℤ} (hs : s ≠ 0)
    (hc : IsCoprime t (243*s^8)) (he : d^2 + 243*s^8 = 4*t^4) :
    False := by
  have hp : Shape 243 (243*s^8) := ⟨0,s,by rw [pow_zero,one_mul]⟩
  have hn : 243*s^8 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hf : (2*t^2+d)*(2*t^2-d) = 243*s^8 := by linear_combination -he
  by_cases ho : IsCoprime 2 (243*s^8)
  · apply impossible (x := 2*t^2+d) (y := 2*t^2-d)
    have ha : 2*t^2+d + (2*t^2-d) = (2*t)^2 := by ring
    exact ⟨hf.symm ▸ hn, by rw [ha,hf]; exact (ho.mul_left hc).pow_left,
      hf.symm ▸ hp, _, ha⟩
  have ht : t%2 = 1 := by
    have ht' := two.coprime_iff_not_dvd.mp (cop_other two hc.symm ho)
    omega
  have h2 : t^2%2 = 1 := by rw [powMod,ht]; decide
  have hd : d%4 = 2 := by
    rw [two.coprime_iff_not_dvd, not_not] at ho
    have h4 : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨s',hs'⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd ho).resolve_left (by decide))
    have h8 : 8 ∣ s^8 := ⟨32*s'^8, by rw [hs']; ring⟩
    exact two_mod_four (by omega)
  obtain ⟨x,hx⟩ : 4 ∣ 2*t^2+d := by omega
  obtain ⟨y,hy⟩ : 4 ∣ 2*t^2-d := by omega
  have ha : x+y = t^2 := by omega
  rw [hx,hy] at hf
  have hm : 243*s^8 = 4*(4*(x*y)) := by rw [← hf]; ring
  rw [hm] at hp hn hc
  exact impossible (x := x) (y := y)
    ⟨by omega, by rw [ha]; exact hc.of_mul_right_right.of_mul_right_right.pow_left,
      hp.divFour.divFour, t, ha⟩

end OAI.NumberTheory.Beal.Eisenstein.Descent334

-- Adapted from OpenAI, Case334.lean
/-
For prior work on the (3,3,4) signature, see Bruin, “On Powers as Sums of Two Cubes”.
The descent here uses Mathlib's not_fermat_42.
-/

namespace OAI.NumberTheory.Beal.Eisenstein

open QuadraticAlgebra Descent334

private theorem fermat_two {r s v : ℤ} (hs : s ≠ 0)
    (he : r^4 = s^4 + 2*v^2) : v = 0 := by
  by_contra hv
  have hr : r ≠ 0 := by
    intro h; rw [h] at he
    nlinarith [sq_nonneg (s^2), sq_pos_of_ne_zero hv]
  exact not_fermat_42 (mul_ne_zero hr hs) hv (c := s^4+v^2) (by rw [mul_pow,he]; ring)

/-- Tracing an Eisenstein fourth power. -/
private def tr (z : Eisenstein) : ℤ := 2*z.re - z.im

private theorem tr_pow (z : Eisenstein) :
    tr (z^4) = 2*((tr z)^2 - z.norm)^2 - (tr z)^4 := by
  simp [tr, pow_succ, norm_def]; ring

private theorem first {x y s : ℤ} {β : Eisenstein} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : ¬3 ∣ x+y)
    (hs : x+y = s^4) (ht : x^2-x*y+y^2 = β.norm^4)
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = β^4 ∨
          ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(β^4)) :
    False := by
  have htr : tr (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)) = -(s^4) := by
    rw [← hs]; simp [tr,sq]; ring
  rw [hs] at hd
  rcases he with he|he
  · rw [he,tr_pow] at htr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hd
    have hf : (tr β)^4 = s^4 + 2*((tr β)^2 - β.norm)^2 := by omega
    have hv := fermat_two hs0 hf
    have hb : β.norm^2 = x+y := by
      rw [hv] at hf
      rw [← sub_eq_zero.mp hv, ← pow_mul, hs]
      simpa using hf
    rw [show β.norm^4 = (x+y)^2 by rw [← hb]; ring] at ht
    exact mul_ne_zero hx hy (by linarith)
  · have hneg (z : Eisenstein) : tr (-z) = -tr z := by simp [tr]; ring
    rw [he,hneg,tr_pow] at htr
    have hv : 3 ∣ (tr β)^2 - β.norm :=
      ⟨β.re^2 - β.re*β.im, by simp only [tr,norm_def]; ring⟩
    have hv2 : 3 ∣ ((tr β)^2 - β.norm)^2 := dvd_pow hv (by decide)
    have hrs (r : ℤ) : r^4%3 = 0 ∨ r^4%3 = 1 := by
      rw [show r^4 = (r^2)^2 by ring]; exact sq_three _
    have hr := hrs (tr β)
    have hs' := hrs s
    omega

/-- Exclusion of two signed cubes equalling a fourth power. -/
theorem no_334 {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (hz : 0 < z) :
    x^3+y^3 ≠ z^4 := by
  intro he
  obtain ⟨e,s,β,h,he'⟩ := split_pm (by decide) hc hz he
  have he1 := h.e_le
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · refine first hx hy (by rw [← h.e_sum]; decide)
      (s := s) (by simpa using h.sum_eq) (β := β) (by simpa using h.norm_eq) ?_
    simpa [show Even (4:ℕ) from ⟨2,rfl⟩] using he'
  · have hs : x+y = 27*s^4 := h.sum_eq
    have ht : x^2-x*y+y^2 = 3*β.norm^4 := by simpa using h.norm_eq
    have hr : (x+y)^2 = 243*s^8*3 := by rw [hs]; ring
    refine no_second h.s_pos.ne' (t := β.norm) ?_ (d := x-y) ?_
    · exact h.coprime_sum.pow_right.of_isCoprime_of_dvd_right ⟨_,hr⟩
    · linarith

end OAI.NumberTheory.Beal.Eisenstein

open OAI.NumberTheory.Beal.Eisenstein

private theorem twisted {u v t : ℕ} (hu : 0 < u) (hv : ¬ 3 ∣ v) (huv : u.Coprime v) :
    4 * v ^ 4 ≠ 243 * u ^ 8 + t ^ 2 := by
  intro h
  have hv3 : IsCoprime (v : ℤ) 3 := by
    exact_mod_cast (Nat.prime_three.coprime_iff_not_dvd.mpr hv).symm.isCoprime
  refine Descent334.no_second (s := (u : ℤ)) (t := (v : ℤ)) (d := (t : ℤ)) (by omega) ?_ ?_
  · rw [show (243 : ℤ) = 3 ^ 5 by decide]
    exact hv3.pow_right.mul_right huv.symm.isCoprime.pow_right
  · rw [add_comm]
    exact_mod_cast h.symm

private theorem untwisted {u v t : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v)
    (hp : t % 2 = u % 2) (hlt : u ^ 4 < t) :
    4 * v ^ 4 ≠ u ^ 8 + 3 * t ^ 2 := by
  intro h
  have hp4 : u ^ 4 % 2 = (u % 2) ^ 4 % 2 := Nat.ModEq.pow 4 (Nat.mod_mod u 2).symm
  have ht4 : t % 2 = u ^ 4 % 2 := by
    rw [hp4, hp]
    rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with hh|hh <;> rw [hh] <;> decide
  have hpar : (t : ℤ) % 2 = (u : ℤ) ^ 4 % 2 := by exact_mod_cast ht4
  have hlt' : (u : ℤ) ^ 4 < t := by exact_mod_cast hlt
  obtain ⟨x,hx⟩ : (2 : ℤ) ∣ (u : ℤ)^4 + t := by omega
  let y := (u : ℤ)^4 - x
  have hs : x + y = (u : ℤ)^4 := by dsimp [y]; omega
  have hd : x - y = (t : ℤ) := by dsimp [y]; omega
  have he : 4 * (v : ℤ)^4 = (u : ℤ)^8 + 3 * (t : ℤ)^2 := by exact_mod_cast h
  rw [show (u : ℤ)^8 = (x+y)^2 by rw [hs]; ring, ← hd] at he
  have hn : x^2-x*y+y^2 = (v : ℤ)^4 := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination -he
  have hc : IsCoprime (x+y) (x^2-x*y+y^2) := by
    rw [hs, hn]
    exact huv.isCoprime.pow_left.pow_right
  obtain ⟨a,b,hab⟩ := hc
  have cop : IsCoprime x y := by
    refine ⟨a + b*(x-y), a + b*y, ?_⟩
    linear_combination hab
  have hz : 0 < (u : ℤ)^4 := by positivity
  apply no_334 (x := x) (y := y) (z := (u : ℤ)*v) (by omega) (by omega) cop (by positivity)
  rw [mul_pow, ← hs, ← hn]
  ring

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v t hu hv _ hv3 huv hp h
  rcases h with ⟨hlt,_,he⟩ | ⟨_,_,he⟩
  · exact untwisted hu hv huv hp hlt he
  · exact twisted hu hv3 huv he
