import E889CharacterRow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! Projective comparison for grouped discrete-log columns. One row may be
undefined when its witness modulus equals the last prime factor of the
offset. Its projected coordinate vector accounts for exactly one further
direction. -/
namespace Erdos889.ProjectiveSieve
open Finset

private def firstNonzero {K : Type*} [Field K] [DecidableEq K] : List K → K
  | [] => 0
  | a :: as => if a = 0 then firstNonzero as else a

private theorem firstNonzero_scale {K : Type*} [Field K] [DecidableEq K]
    (t : K) (ht : t ≠ 0) (xs : List K) :
    firstNonzero (xs.map (t * ·)) = t * firstNonzero xs := by
  induction xs with
  | nil => simp [firstNonzero]
  | cons x xs ih =>
    by_cases h : x=0 <;> simp [firstNonzero,h,ht,ih]

/-- Normalize by the first nonzero coordinate. The zero column maps to zero. -/
def key {d : ℕ} {K : Type*} [Field K] [DecidableEq K] (v : Fin d → K) : Fin d → K :=
  (firstNonzero (List.ofFn v))⁻¹ • v

theorem key_scale {d : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (t : K) (ht : t ≠ 0) (v : Fin d → K) : key (t • v) = key v := by
  have h : List.ofFn (t • v) = (List.ofFn v).map (t * ·) := by
    rw [List.map_ofFn]
    rfl
  rw [key,h,firstNonzero_scale t ht,mul_inv_rev,smul_smul]
  simp [ht,key]

/-- The erasure direction alone, and the lines through R+tE, exhaust the
possible directions of a nontrivial combination of R and E. -/
theorem projective_obstruction {d : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {P R E : Fin d → K} {a b c : K}
    (eq : a • P + b • R = c • E)
    (nonzero : P ≠ 0)
    (err : key P ≠ key E)
    (lines : ∀ t : K, key P ≠ key (R + t • E)) : a=0 := by
  by_contra ha
  have shape : P = (-(a⁻¹*b)) • R + (a⁻¹*c) • E := by
    funext i
    have hi := congrFun eq i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
    field_simp [ha]
    linear_combination hi
  by_cases hb : b=0
  · simp only [hb,mul_zero,neg_zero,zero_smul,zero_add] at shape
    by_cases hc : c=0
    · exact nonzero (by simpa [hc] using shape)
    · exact err (by rw [shape,key_scale _ (mul_ne_zero (inv_ne_zero ha) hc)])
  · let h := -(a⁻¹*b)
    have hn : h ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb)
    have line : P = h • (R + ((a⁻¹*c)/h) • E) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ hn]
      exact shape
    exact lines _ (by rw [line,key_scale _ hn])

def errorColumn {m : ℕ} {K : Type*} [Field K] (q : Fin m → ℕ) (r : ℕ) : Fin m → K :=
  fun i => if q i = r then 1 else 0

private theorem one_erasure {m : ℕ} {K : Type*} [Field K]
    (q : Fin m → ℕ) (inj : Function.Injective q) (r : ℕ) (v : Fin m → K)
    (h : ∀ i, q i ≠ r → v i = 0) : ∃ e : K, v = e • errorColumn q r := by
  by_cases used : ∃ i, q i = r
  · obtain ⟨j,hj⟩ := used
    refine ⟨v j,?_⟩
    funext i
    by_cases hi : q i = r
    · have eq := inj (hi.trans hj.symm)
      subst i
      simp [errorColumn,hj]
    · simp [errorColumn,hi,h i hi]
  · refine ⟨0,?_⟩
    funext i
    simp [h i (fun e => used ⟨i,e⟩)]

/-- Project the raw character equations. The rows indexed by primes other
than r are valid. The coefficient left on the p column must vanish if its
projective key matches none of the erasure lines. -/
theorem coefficient_zero {d m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (q : Fin m → ℕ) (inj : Function.Injective q) (r p : ℕ)
    (group : Finset ℕ) (raw : ℕ → Fin m → K) (delta : ℕ → K)
    (T : (Fin m → K) →ₗ[K] (Fin d → K))
    (kills : ∀ b ∈ group, T (raw b) = 0)
    (balanced : ∀ i, q i ≠ r → delta p * raw p i + delta r * raw r i +
      ∑ b ∈ group, delta b * raw b i = 0)
    (nz : T (raw p) ≠ 0)
    (err : key (T (raw p)) ≠ key (T (errorColumn q r)))
    (lines : ∀ t : K, key (T (raw p)) ≠ key (T (raw r) + t • T (errorColumn q r))) :
    delta p = 0 := by
  let v := delta p • raw p + delta r • raw r + ∑ b ∈ group, delta b • raw b
  have hv (i) (hi : q i ≠ r) : v i = 0 := by
    simpa only [v,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using balanced i hi
  obtain ⟨e,he⟩ := one_erasure q inj r v hv
  have zero : (∑ b ∈ group, delta b • T (raw b)) = 0 :=
    sum_eq_zero (fun b hb => by rw [kills b hb,smul_zero])
  have proj := congrArg T he
  simp only [v,map_add,map_smul,map_sum,zero,add_zero] at proj
  exact projective_obstruction proj nz err lines

/-- A whole band can share the same projected columns. Here s is the fixed
group of bases, r is the one remaining base, and p is the missing prime.
When the projective comparison separates p from r it certifies divisibility
of the actual exponent of p in n+k. -/
theorem divides_exponent {m d ell n k p r : ℕ} [Fact ell.Prime]
    (q : Fin m → ℕ) (inj : Function.Injective q) (s : Finset ℕ)
    (pr : p≠r) (pn : p∉s) (rn : r∉s) (kp : 0<k) (kl : k<p)
    (sx : (n+k).primeFactors ⊆ insert p (insert r s)) (sk : k.primeFactors ⊆ insert p (insert r s))
    (c : Fin m → ℕ → ℕ) (t z : Fin m → ℕ)
    (rows : ∀ i, q i ≠ r → q i ∣ n ∧ ((z i : ZMod (q i))^ell = 1) ∧
      (z i : ZMod (q i)) ≠ 1 ∧
      ∀ b ∈ insert p (insert r s), (b : ZMod (q i))^(t i) = (z i : ZMod (q i))^(c i b))
    (T : (Fin m → ZMod ell) →ₗ[ZMod ell] (Fin d → ZMod ell))
    (kills : ∀ b ∈ s, T (fun i => (c i b : ZMod ell)) = 0)
    (nz : T (fun i => (c i p : ZMod ell)) ≠ 0)
    (err : key (T (fun i => (c i p : ZMod ell))) ≠ key (T (errorColumn q r)))
    (lines : ∀ a : ZMod ell, key (T (fun i => (c i p : ZMod ell))) ≠
      key (T (fun i => (c i r : ZMod ell)) + a • T (errorColumn q r))) :
    ell ∣ (n+k).factorization p := by
  let raw (b : ℕ) (i : Fin m) : ZMod ell := c i b
  let delta (b : ℕ) : ZMod ell := ((n+k).factorization b : ZMod ell) - k.factorization b
  have pm : p ∉ insert r s := by simp [pr,pn]
  have h (i) (good : q i ≠ r) : delta p * raw p i + delta r * raw r i +
      ∑ b ∈ s, delta b * raw b i = 0 := by
    obtain ⟨dvd,ret,no,logs⟩ := rows i good
    have res : Nat.ModEq (q i) (n+k) k := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr dvd).add_right k
    have row := CharacterRow.balance (insert p (insert r s)) (c i) (Nat.add_pos_right _ kp) kp
      sx sk res (Fact.out : ell.Prime) ret no logs
    have eq := (ZMod.natCast_eq_natCast_iff ..).mpr row
    simp only [Nat.cast_sum,Nat.cast_mul] at eq
    have diff : ∑ b ∈ insert p (insert r s), delta b * raw b i = 0 := by
      simp only [delta,raw,sub_mul,sum_sub_distrib,sub_eq_zero]
      simpa only [mul_comm] using eq
    simpa only [sum_insert pm,sum_insert rn,add_assoc] using diff
  have final := coefficient_zero q inj r p s raw delta T kills h nz err lines
  rw [show delta p = ((n+k).factorization p : ZMod ell) by
    simp only [delta,Nat.factorization_eq_zero_of_lt kl,Nat.cast_zero,sub_zero]] at final
  exact (ZMod.natCast_eq_zero_iff ..).mp final

/-- Two distinct prime divisors above a cutoff would exceed this band. -/
theorem one_large_factor {k B u : ℕ} (pos : 0<k) (upper : k≤B) (room : B<(u+1)^2) :
    (k.primeFactors.filter (u < ·)).card ≤ 1 := by
  let s := k.primeFactors.filter (u < ·)
  have dv := (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset (u < ·) k.primeFactors)).trans
    (Nat.prod_primeFactors_dvd k)
  have h : (u+1)^s.card ≤ k := calc
    _ = ∏ _b ∈ s, (u+1) := by simp
    _ ≤ ∏ b ∈ s, b := Finset.prod_le_prod' (fun _ hb => (mem_filter.mp hb).2)
    _ ≤ k := Nat.le_of_dvd pos dv
  by_contra! bad
  exact (Nat.not_lt_of_ge (((Nat.pow_le_pow_right (by omega : 1≤u+1) bad).trans h).trans upper)) room

end Erdos889.ProjectiveSieve
#print axioms Erdos889.ProjectiveSieve.projective_obstruction
#print axioms Erdos889.ProjectiveSieve.divides_exponent
#print axioms Erdos889.ProjectiveSieve.one_large_factor
