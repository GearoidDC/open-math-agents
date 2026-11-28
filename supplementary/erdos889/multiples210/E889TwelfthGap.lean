import E889SecondMissing
import Mathlib.FieldTheory.Finite.Basic

/-! Twelfth powers force two distinct odd prime divisors at twice the offset.
Both primes are 1 modulo 8, by Fermat's little theorem. -/
namespace Erdos889.TwelfthGap
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private theorem odd_factor {x : ℕ} (large : 2<x) (four : ¬4∣x) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣x := by
  by_cases even : 2∣x
  · obtain ⟨a,rfl⟩ := even
    obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
    refine ⟨p,pp,?_,dvd_mul_of_dvd_right hp 2⟩
    rintro rfl
    exact four (Nat.mul_dvd_mul_left 2 hp)
  · obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd (by omega : x≠1)
    exact ⟨p,pp,fun eq => even (eq ▸ hp),hp⟩

theorem eight {p z : ℕ} (pp : p.Prime) (odd : p≠2) (hit : p∣z^12+1) : 8∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let a : ZMod p := (z : ZMod p)^3
  have h := (ZMod.natCast_eq_zero_iff ..).mpr hit
  have add : a^4+1=0 := by simpa only [a,←pow_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using h
  have neg : a^4= -1 := eq_neg_of_add_eq_zero_left add
  have neq : a^4≠1 := by
    intro one
    have zero : (2 : ZMod p)=0 := by simpa [one,one_add_one_eq_two] using add
    have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp zero
    exact odd ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp dvd |>.resolve_left pp.ne_one)
  have full : a^8=1 := by rw [show (8:ℕ)=4*2 from rfl,pow_mul,neg]; norm_num
  have ord : orderOf a=8 := orderOf_eq_prime_pow (p:=2) (n:=2) neq full
  have nz : a≠0 := by rintro e; simp [e] at full
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem obstruct {n k z : ℕ} (pos : 0<k) (big : 1<z) (shape : n+k=k*z^12)
    (old : ∀ q : ℕ, q.Prime → q≤2*k → 8∣q-1 → ¬q∣n+2*k) (sol : v_l 1 n=1) : False := by
  let w := z^4-1
  have wz : w+1=z^4 := by dsimp only [w]; have h := Nat.pow_pos (by omega : 0<z) (n:=4); omega
  have large : 16≤z^4 := Nat.pow_le_pow_left big 4
  let A := w+2
  let B := w^2+w+1
  have prod : A*B=z^12+1 := calc
    _ = (w+1)^3+1 := by dsimp only [A,B]; ring
    _ = _ := by rw [wz,←pow_mul]
  have four : ¬4∣A := by
    have az : A=z^4+1 := by dsimp only [A]; omega
    have tab : ∀ i : Fin 4, (i.val^4+1)%4≠0 := by decide
    intro d
    have h := ((Nat.mod_modEq z 4).pow 4).add_right 1
    exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ (h.trans (Nat.modEq_zero_iff_dvd.mpr (az ▸ d)))
  have oddB : ¬2∣B := by
    have tab : ∀ i : Fin 2, (i.val^2+i.val+1)%2≠0 := by decide
    exact fun d => tab ⟨_,Nat.mod_lt _ (by decide)⟩
      (((((Nat.mod_modEq w 2).pow 2).add (Nat.mod_modEq w 2)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr d))
  obtain ⟨p,pp,np,hp⟩ := odd_factor (by dsimp only [A]; omega) four
  obtain ⟨q,pq,nq,hq⟩ := odd_factor (by dsimp only [B]; omega) (fun d => oddB ((by decide : 2∣4).trans d))
  have shift : n+2*k=k*(A*B) := by rw [prod,Nat.mul_add,mul_one,←shape]; omega
  have fresh {r : ℕ} (pr : r.Prime) (nr : r≠2) (dr : r∣A*B) : 2*k<r := by
    by_contra! small
    exact old r pr small (eight pr nr (prod ▸ dr)) (shift ▸ dvd_mul_of_dvd_right dr k)
  have pAB := dvd_mul_of_dvd_left hp B
  have qAB := dvd_mul_of_dvd_right hq A
  have distinct : p≠q := by
    rintro rfl
    have id : B+3*A=A^2+3 := by dsimp only [A,B]; ring
    have d3 := dvd_add hq (dvd_mul_of_dvd_right hp 3)
    rw [id] at d3
    have small := Nat.le_of_dvd (by decide : 0<3) ((Nat.dvd_add_iff_right (dvd_pow hp (by decide : 2≠0))).mpr d3)
    have mult := eight pp np (prod ▸ pAB)
    have two := pp.two_le
    clear * - small mult two
    omega
  exact two_primes (by omega : 0<2*k) pp pq distinct (fresh pp np pAB) (fresh pq nq qAB)
    (shift ▸ dvd_mul_of_dvd_right pAB k) (shift ▸ dvd_mul_of_dvd_right qAB k) sol

theorem exclude {n k z : ℕ} (pos : 0<k) (big : 1<z) (shape : n+k=k*z^12)
    (prior : ∀ q : ℕ, q.Prime → q≤2*k → q∣n)
    (safe : ∀ q ∈ k.primeFactors, ¬8∣q-1) (sol : v_l 1 n=1) : False := by
  apply obstruct pos big shape _ sol
  intro q pr small eightq hit
  have dk := (Nat.dvd_add_iff_right (prior q pr small)).mpr hit
  have nq : q≠2 := by rintro rfl; norm_num at eightq
  have old := (pr.dvd_mul.mp dk).resolve_left (fun h => nq (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left pr.ne_one))
  exact safe q (Nat.mem_primeFactors.mpr ⟨pr,old,pos.ne'⟩) eightq

end Erdos889.TwelfthGap
#print axioms Erdos889.TwelfthGap.exclude
