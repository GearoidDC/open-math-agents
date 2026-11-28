import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.NormNum

/-! A bounded primitive divisor criterion for the even cyclotomic indices used
in the first-hit sieve. The only finite power-residue test involves the prime
divisors of the index, independently of the size of the cyclotomic polynomial. -/
namespace Erdos889.PrimitiveIndex
open Polynomial Finset

noncomputable def value (m z : ℕ) : ℕ := ((cyclotomic m ℤ).eval (z:ℤ)).natAbs

def geometric (p t : ℕ) : ℕ := ∑ i ∈ range p, t^i

theorem value_dvd_geometric {h p z : ℕ} (hp : 1<p) (hh : 0<h) (hz : 1<z) :
    value (h*p) z ∣ geometric p (z^h) := by
  have proper : h ∈ (h*p).properDivisors := Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right h p,lt_mul_of_one_lt_right hh hp⟩
  have polys := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have ev := map_dvd (evalRingHom (z:ℤ)) polys
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at ev
  have nz : (z:ℤ)^h-1≠0 := by
    have : (1:ℤ)<(z:ℤ)^h := one_lt_pow₀ (by exact_mod_cast hz) hh.ne'
    omega
  have expand : (z:ℤ)^(h*p)-1 = ((z:ℤ)^h-1)*(∑ i ∈ range p, ((z:ℤ)^h)^i) := by
    rw [mul_comm ((z:ℤ)^h-1),geom_sum_mul,pow_mul]
  rw [expand] at ev
  have dd := (mul_dvd_mul_iff_left nz).mp ev
  apply Int.dvd_natCast.mp
  simpa only [geometric,Nat.cast_sum,Nat.cast_pow] using dd

def validPrime (p : ℕ) : Bool := decide (∀ t : Fin (p^2), ¬p^2∣geometric p t.val)

theorem no_square {m z p : ℕ} (pp : p.Prime) (mp : 0<m) (four : 4∣m) (pd : p∣m)
    (large : 1<z) (check : p≠2 → validPrime p=true) : ¬p^2∣value m z := by
  intro twice
  let h := m/p
  have eq : h*p=m := Nat.div_mul_cancel pd
  have pos : 0<h := Nat.pos_of_ne_zero (fun h0 => by rw [h0,zero_mul] at eq; exact mp.ne' eq.symm)
  have dvd := twice.trans (eq ▸ value_dvd_geometric pp.one_lt pos large)
  by_cases p2 : p=2
  · subst p
    obtain ⟨a,ha⟩ := four
    have h2 : h=2*a := by omega
    rw [h2,mul_comm 2 a,pow_mul] at dvd
    have gg : geometric 2 ((z^a)^2) = 1+(z^a)^2 := by simp [geometric,Finset.sum_range_succ]
    rw [gg] at dvd
    have tab : ∀ t : Fin 4, (1+t.val^2)%4≠0 := by decide
    exact tab ⟨z^a%4,Nat.mod_lt _ (by decide)⟩ (((Nat.mod_modEq (z^a) 4).pow 2).add_left 1 |>.trans
      (Nat.modEq_zero_iff_dvd.mpr dvd))
  · have prop : ∀ t : Fin (p^2), ¬p^2∣geometric p t.val := of_decide_eq_true (check p2)
    let t := z^h
    have congr : Nat.ModEq (p^2) (geometric p (t%(p^2))) (geometric p t) :=
      Nat.ModEq.sum (fun i _ => (Nat.mod_modEq _ _).pow i)
    exact prop ⟨t%(p^2),Nat.mod_lt _ (pow_pos pp.pos 2)⟩
      (Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr dvd)))

theorem primitive {m z : ℕ} (four : 4∣m) (pos : 1<m) (large : 1<z)
    (bound : m≤(z-1)^m.totient) (test : ∀ p, p.Prime → p∣m → p≠2 → validPrime p=true) :
    ∃ p : ℕ, p.Prime ∧ p∣value m z ∧ orderOf (z : ZMod p) = m := by
  have big : m<value m z := bound.trans_lt (sub_one_pow_totient_lt_natAbs_cyclotomic_eval pos large.ne')
  have ex : ∃ p, Nat.Prime p ∧ p∣value m z ∧ ¬p∣m := by
    by_contra! no
    have div : value m z∣m := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd m _).mpr
      intro p k pp hit
      cases k with
      | zero => simp
      | succ k =>
        have pd := no p pp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hit)
        cases k with
        | zero => simpa using pd
        | succ k => exact False.elim (no_square pp (by omega) four pd large (test p pp pd)
            ((pow_dvd_pow p (by omega : 2≤k+1+1)).trans hit))
    exact (Nat.le_of_dvd (by omega) div).not_gt big
  obtain ⟨p, pp, dvd, nd⟩ := ex
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero (m : ZMod p) := ⟨fun zero => nd ((ZMod.natCast_eq_zero_iff ..).mp zero)⟩
  refine ⟨p,pp,dvd,(isRoot_cyclotomic_iff.mp ?_).eq_orderOf.symm⟩
  have dInt := Int.natCast_dvd.mpr dvd
  have zmod := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dInt
  change (cyclotomic m (ZMod p)).eval (z:ZMod p)=0
  rw [←map_cyclotomic_int m (ZMod p)]
  rw [show (z : ZMod p)=(Int.castRingHom (ZMod p)) (z:ℤ) by simp,eval_map_apply]
  exact zmod

end Erdos889.PrimitiveIndex
