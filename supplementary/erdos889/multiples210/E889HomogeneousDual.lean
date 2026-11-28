import E889LogBook
import E889SecondMissing

/-! A single weighted sum of full discrete logarithms can force a composite
divisor of the exponent of a least missing prime. The row moduli can differ. -/
namespace Erdos889.HomogeneousDual
open Finset LogBook

structure Group where
  bases : List ℕ
  weights : List (ℕ × ℕ)
  modulus : ℕ

def coeff (book : Book) (g : Group) (b : ℕ) :=
  ∑ i ∈ g.weights.toFinset, i.2 * log book i.1 b

def valid (book : Book) (p bound : ℕ) (g : Group) : Bool :=
  let s := g.bases.toFinset
  decide (bound<g.modulus ∧ p∈s ∧
    ∀ b∈s, Nat.ModEq g.modulus (coeff book g b) (if b=p then 1 else 0)) &&
  g.weights.all (fun i => decide (i.1<book.size ∧ i.1.Prime ∧ i.1<p ∧
    g.modulus∣i.2*(i.1-1) ∧ ∀ b∈s, ¬i.1∣b))

theorem divisor {book : Book} (trusted : Trusted book) {p n k bound : ℕ} (g : Group)
    (ok : valid book p bound g = true) (kp : 0<k) (lt : k<p)
    (sx : (n+k).primeFactors ⊆ g.bases.toFinset) (sk : k.primeFactors ⊆ g.bases.toFinset)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) : g.modulus∣(n+k).factorization p := by
  obtain ⟨good,rs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,mem,unit⟩ := of_decide_eq_true good
  let s := g.bases.toFinset
  let w := g.weights.toFinset
  have each (i : ℕ × ℕ) (hi : i∈w) :=
    of_decide_eq_true (List.all_eq_true.mp rs i (List.mem_toFinset.mp hi))
  have obs {x : ℕ} (pos : 0<x) (sub : x.primeFactors ⊆ s)
      (cong : ∀ q : ℕ, q.Prime → q<p → Nat.ModEq q x k) (i : ℕ × ℕ) (hi : i∈w) :
      Nat.ModEq (i.1-1) (∑ b ∈ s, log book i.1 b * x.factorization b) (log book i.1 k) := by
    obtain ⟨size,prime,less,_,units⟩ := each i hi
    have ku : ¬i.1∣k := fun h => units _ (sk (prime.mem_primeFactors h kp.ne')) (dvd_refl _)
    obtain ⟨hm,ret,short,_⟩ := of_decide_eq_true (trusted i.1 size prime)
    apply AffineCharacter.row s (log book i.1) pos sub (cong _ prime less)
      (by omega : 0 < i.1-1) (z:=(entry book i.1).generator) (t:=1)
    · apply AffineCharacter.order_verified (by omega)
      · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
      · intro a ha
        simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using short a ha
    · simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
        (observed trusted size prime ku)
    · intro b hb
      simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
        (observed trusted size prime (units b hb))
  have sums {x : ℕ} (pos : 0<x) (sub : x.primeFactors ⊆ s)
      (cong : ∀ q : ℕ, q.Prime → q<p → Nat.ModEq q x k) :
      Nat.ModEq g.modulus (x.factorization p) (coeff book g k) := by
    have H := AffineCharacter.combine w s (fun i => log book i.1) x.factorization
      (fun i => log book i.1 k) (fun i => i.1-1) Prod.snd g.modulus (obs pos sub cong)
      (fun i hi => (each i hi).2.2.2.1)
    have iso := Nat.ModEq.sum (s:=s) (fun b hb => (unit b hb).mul_right (x.factorization b))
    have single : Nat.ModEq g.modulus (∑ b∈s, coeff book g b * x.factorization b)
        (x.factorization p) := by simpa [s,ite_mul,mem] using iso
    exact single.symm.trans H
  have H := (sums (Nat.add_pos_right n kp) sx (fun q pq hq => by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (prior q pq hq)).add_right k)).trans
    (sums kp sk (fun _ _ _ => Nat.ModEq.refl _)).symm
  rw [Nat.factorization_eq_zero_of_lt lt] at H
  exact Nat.modEq_zero_iff_dvd.mp H

end Erdos889.HomogeneousDual
#print axioms Erdos889.HomogeneousDual.divisor
