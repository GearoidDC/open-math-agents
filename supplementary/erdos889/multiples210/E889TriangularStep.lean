import E889TriangularArithmetic
import E889LogBook
import E889TreeVerifier

/-! Cover positive exponent tuples using a triangular system of congruences.
At each step previously chosen exponents contribute a known term; the current
coordinate is determined modulo a certified period. -/
namespace Erdos889.TriangularStep
open Finset LogBook

/-- Coefficients of a weighted combination of discrete-log equations. -/
def total (book : Book) (weights : List (ℕ × ℕ)) (b : ℕ) :=
  ∑ i ∈ weights.toFinset, i.2 * log book i.1 b

theorem row {book : Book} (trust : Trusted book) {x D T N : ℕ} (bases : Finset ℕ)
    (weights : List (ℕ × ℕ)) (xp : 0<x) (supp : x.primeFactors ⊆ bases)
    (res : Nat.ModEq D x T)
    (rows : ∀ i ∈ weights.toFinset, i.1<book.size ∧ i.1.Prime ∧ i.1∣D ∧
      N∣i.2*(i.1-1) ∧ ¬i.1∣T ∧ ∀ b ∈ bases, ¬i.1∣b) :
    Nat.ModEq N (∑ b ∈ bases, total book weights b * x.factorization b) (total book weights T) := by
  apply AffineCharacter.combine weights.toFinset bases (fun i => log book i.1) x.factorization
    (fun i => log book i.1 T) (fun i => i.1-1) Prod.snd N _ (fun i hi => (rows i hi).2.2.2.1)
  intro i hi
  obtain ⟨lt,prime,dq,_,unit,units⟩ := rows i hi
  obtain ⟨_,ret,short,_⟩ := of_decide_eq_true (trust i.1 lt prime)
  apply AffineCharacter.row bases (log book i.1) xp supp (res.of_dvd dq)
    (by omega : 0 < i.1-1) (z:=(entry book i.1).generator) (t:=1)
  · apply AffineCharacter.order_verified (by omega)
    · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
    · intro a ha
      simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using short a ha
  · simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr (observed trust lt prime unit)
  · intro b hb
    simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
      (observed trust lt prime (units b hb))

theorem normalized {book : Book} (trust : Trusted book) {x D T N t : ℕ} (bases : Finset ℕ)
    (weights : List (ℕ × ℕ)) (c : ℕ → ℕ) (xp : 0<x) (supp : x.primeFactors ⊆ bases)
    (res : Nat.ModEq D x T)
    (rows : ∀ i ∈ weights.toFinset, i.1<book.size ∧ i.1.Prime ∧ i.1∣D ∧
      N∣i.2*(i.1-1) ∧ ¬i.1∣T ∧ ∀ b ∈ bases, ¬i.1∣b)
    (coeffs : ∀ b ∈ bases, Nat.ModEq N (total book weights b) (c b))
    (target : Nat.ModEq N (total book weights T) t) :
    Nat.ModEq N (∑ b ∈ bases, c b*x.factorization b) t := by
  have h := Nat.ModEq.sum (s:=bases) (fun b hb => (coeffs b hb).mul_right (x.factorization b))
  exact h.symm.trans ((row trust bases weights xp supp res rows).trans target)

end Erdos889.TriangularStep
#print axioms Erdos889.TriangularStep.row
