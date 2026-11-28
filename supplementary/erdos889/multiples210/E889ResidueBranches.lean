import E889DualLeaf
import E889SecondMissing
import E889SmallOffsets

/-! Sound local rules for subdividing a residue class and proving that
every possible first offset at a new prime is impossible. -/
namespace Erdos889.ResidueBranches
set_option exponentiation.threshold 700000
open Finset
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

def EmptyClass (D R : ℕ) : Prop :=
  ∀ {n : ℕ}, 330<n → v_l 1 n=1 → Nat.ModEq D n R → False

/-- A single base-q digit suffices to partition an existing residue class. -/
theorem refine_class {D R q : ℕ} (lt : R<D) (pos : 0<q)
    (children : ∀ i : Fin q, EmptyClass (D*q) (R+D*i.val)) : EmptyClass D R := by
  intro n big sol h
  have rem : n%D=R := Eq.trans h (Nat.mod_eq_of_lt lt)
  have decomp := Nat.mod_add_div n D
  rw [rem] at decomp
  apply children ⟨(n/D)%q,Nat.mod_lt _ pos⟩ big sol
  nth_rw 1 [← decomp]
  exact ((Nat.mod_modEq (n/D) q).symm.mul_left' D).add_left R

def support (R d h : ℕ) := insert h (d.primesLE.filter fun b => b∣R+d)

def hitOK (D R d h : ℕ) : Bool :=
  decide (0<d ∧ d<h ∧ d≤690000 ∧ h.Prime ∧ h∣D ∧ h∣R+d ∧ ∀ b ∈ d.primesLE, b∣D)

private theorem hit_support {D R n d h : ℕ} (res : Nat.ModEq D n R)
    (sol : v_l 1 n=1) (ok : hitOK D R d h = true) :
    (n+d).primeFactors = support R d h := by
  obtain ⟨pos,lt,_,prime,dv,hit,all⟩ := of_decide_eq_true ok
  have convertDvd (b : ℕ) (bd : b∣D) : b∣n+d ↔ b∣R+d := by
    rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun t => ((res.of_dvd bd).add_right d).symm.trans t,
           fun t => ((res.of_dvd bd).add_right d).trans t⟩
  rw [SecondMissing.recursive_support sol prime pos lt ((convertDvd _ dv).mpr hit),support]
  congr 1
  exact Finset.filter_congr fun b hb => convertDvd b (all b hb)

theorem at_hit {D R d h : ℕ} (hit : hitOK D R d h = true)
    (kill : ∀ {x : ℕ}, 0<x → x.primeFactors= support R d h → Nat.ModEq D x (R+d) →
      x < 2^650918 → False) : EmptyClass D R := by
  intro n big sol res
  obtain ⟨pos,_,small,_,_,_,_⟩ := of_decide_eq_true hit
  have cap := (Multiples.further_solutions_40 big sol).2.1
  have dd : d<2^650917 := lt_of_le_of_lt small
    (lt_of_lt_of_le (by decide : 690000<2^20)
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 20≤650917)))
  apply kill (Nat.add_pos_right _ pos) (hit_support res sol hit) (res.add_right d)
  rw [show (650918:ℕ)=650917+1 from rfl,pow_succ,Nat.mul_two]
  exact Nat.add_lt_add cap dd

def autoOK (D R k p q : ℕ) : Bool := decide (q.Prime ∧ q∣D ∧ q∣R+k ∧ 0<k ∧ k<q ∧
  ((k=1 ∧ q≤10^20) ∨ (p.Prime ∧ k<p ∧ p≠q ∧ p∣D ∧ p∣R+k)))

theorem automatic {D R k p q : ℕ} (ok : autoOK D R k p q = true) : EmptyClass D R := by
  intro n big sol res
  obtain ⟨pq,dq,hq,kp,kq,stop⟩ := of_decide_eq_true ok
  have lift (a : ℕ) (ad : a∣D) (div : a∣R+k) : a∣n+k :=
    Nat.modEq_zero_iff_dvd.mp (((res.of_dvd ad).add_right k).trans (Nat.modEq_zero_iff_dvd.mpr div))
  have hit := lift q dq hq
  rcases stop with ⟨rfl,sm⟩|⟨pp,lt,ne,dp,hp⟩
  · exact (Nat.not_lt_of_ge sm) (SmallOffsets.successor_divisor_large big sol pq hit)
  · exact two_primes kp pp pq ne lt kq (lift p dp hp) hit sol

end Erdos889.ResidueBranches
#print axioms Erdos889.ResidueBranches.at_hit
#print axioms Erdos889.ResidueBranches.refine_class
