import E889CharacterRow
import Mathlib.Algebra.BigOperators.ModEq

/-! Certificates for isolating the exponent of the least missing prime by
adding discrete-log congruences from several smaller primes. -/
namespace Erdos889.RankSieve
open Finset

structure Row where
  q : ℕ
  t : ℕ
  z : ℕ
  logs : List (ℕ × ℕ)

def coeff (r : Row) (b : ℕ) := (r.logs.lookup b).getD 0

def rowOK (p ell : ℕ) (s : Finset ℕ) (r : Row) : Bool :=
  decide (r.q.Prime ∧ r.q < p ∧ Nat.ModEq r.q (r.z^ell) 1 ∧ ¬Nat.ModEq r.q r.z 1 ∧
    ∀ b ∈ s, Nat.ModEq r.q (b^r.t) (r.z^(coeff r b)))

def total (rs : List Row) (b : ℕ) := (rs.map (fun r => coeff r b)).sum

abbrev Certificate := ℕ × List Row

def valid (p : ℕ) (s : Finset ℕ) (c : Certificate) : Bool :=
  decide (c.1.Prime ∧ ∀ b ∈ s, Nat.ModEq c.1 (total c.2 b) (if b = p then 1 else 0)) &&
    c.2.all (rowOK p c.1 s)

private theorem one_row {p k n ell : ℕ} {s : Finset ℕ} {r : Row}
    (pos : 0<k) (sx : (n+k).primeFactors ⊆ s) (sk : k.primeFactors ⊆ s)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (prime : ell.Prime) (ok : rowOK p ell s r = true) :
    Nat.ModEq ell (∑ b ∈ s, coeff r b * (n+k).factorization b)
      (∑ b ∈ s, coeff r b * k.factorization b) := by
  obtain ⟨pq,lt,ret,ntr,logs⟩ := of_decide_eq_true ok
  have modEq : Nat.ModEq r.q (n+k) k := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (prior _ pq lt)).add_right k
  apply CharacterRow.balance s (coeff r) (Nat.add_pos_right _ pos) pos sx sk modEq prime
    (z:=r.z) (t:=r.t)
  · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
  · simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_one] using ntr
  · intro b hb
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr (logs b hb)

private theorem combined {p k n ell : ℕ} {s : Finset ℕ} (rs : List Row)
    (pos : 0<k) (sx : (n+k).primeFactors ⊆ s) (sk : k.primeFactors ⊆ s)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (prime : ell.Prime)
    (ok : rs.all (rowOK p ell s) = true) :
    Nat.ModEq ell (∑ b ∈ s, total rs b * (n+k).factorization b)
      (∑ b ∈ s, total rs b * k.factorization b) := by
  induction rs with
  | nil => simp [total,Nat.ModEq]
  | cons r rs ih =>
    obtain ⟨h,t⟩ := (Bool.and_eq_true_iff.mp ok)
    simpa only [total,List.map_cons,List.sum_cons,Nat.add_mul,Finset.sum_add_distrib] using
      (one_row pos sx sk prior prime h).add (ih t)

theorem divisor {p k n : ℕ} {s : Finset ℕ} (c : Certificate)
    (pos : 0<k) (lt : k<p) (pm : p∈s) (sx : (n+k).primeFactors ⊆ s) (sk : k.primeFactors ⊆ s)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (ok : valid p s c = true) :
    c.1 ∣ (n+k).factorization p := by
  obtain ⟨ok₁,ok₂⟩ := (Bool.and_eq_true_iff.mp ok)
  obtain ⟨pr,unit⟩ := of_decide_eq_true ok₁
  have isolate (f : ℕ → ℕ) : Nat.ModEq c.1 (∑ b ∈ s, total c.2 b * f b) (f p) := by
    have H := Nat.ModEq.sum (s:=s) (fun b hb => (unit b hb).mul_right (f b))
    simpa [ite_mul,pm] using H
  have h := (isolate _).symm.trans ((combined c.2 pos sx sk prior pr ok₂).trans (isolate _))
  rw [Nat.factorization_eq_zero_of_lt lt] at h
  exact Nat.modEq_zero_iff_dvd.mp h

def forced (cs : List Certificate) := cs.foldr (fun c d => Nat.lcm c.1 d) 1

theorem forced_dvd {p k n : ℕ} {s : Finset ℕ} (cs : List Certificate)
    (pos : 0<k) (lt : k<p) (pm : p∈s) (sx : (n+k).primeFactors ⊆ s) (sk : k.primeFactors ⊆ s)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (ok : cs.all (valid p s) = true) :
    forced cs ∣ (n+k).factorization p := by
  induction cs with
  | nil => exact one_dvd _
  | cons c cs ih =>
    obtain ⟨h,t⟩ := (Bool.and_eq_true_iff.mp ok)
    exact Nat.lcm_dvd (divisor c pos lt pm sx sk prior h) (ih t)

end Erdos889.RankSieve
#print axioms Erdos889.RankSieve.forced_dvd
