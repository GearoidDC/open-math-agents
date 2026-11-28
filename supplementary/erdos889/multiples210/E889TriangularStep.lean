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

theorem reject {h m A e t : ℕ}
    (actual : Nat.ModEq (h*m) (A+h*e) t) (bad : ¬Nat.ModEq h A t) : False := by
  have zero : Nat.ModEq h (h*e) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right h e)
  have shift : Nat.ModEq h (A+h*e) A := by simpa only [add_zero] using zero.add_left A
  exact bad (shift.symm.trans (actual.of_dvd (dvd_mul_right h m)))

def remainder (m A t : ℕ) := (t%m+m-A%m)%m

theorem remainder_spec {m : ℕ} (pos : 0 < m) (A t : ℕ) : Nat.ModEq m (A+remainder m A t) t := by
  have le := Nat.mod_lt A pos
  have eq : A%m+(t%m+m-A%m)=t%m+m := by omega
  have reduce : Nat.ModEq m (A+remainder m A t) (A%m+(t%m+m-A%m)) :=
    (Nat.mod_modEq A m).symm.add (Nat.mod_modEq _ _)
  rw [eq] at reduce
  exact reduce.trans (by simp [Nat.ModEq])

theorem residue {m A e t : ℕ} (hm : 0 < m) (eq : Nat.ModEq m (A+e) t) : e%m=remainder m A t := by
  have h := Nat.ModEq.add_left_cancel' A (eq.trans (remainder_spec hm A t).symm)
  exact h.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hm))

/-- Given a checked residue r, testing these bounded multiples of m covers
the whole exponent coordinate regardless of the lattice algorithm used. -/
theorem enumerate {h m A e t r B : ℕ} {P : ℕ → Prop} (scale : 0 < h)
    (actual : Nat.ModEq (h*m) (A+h*e) t) (witness : Nat.ModEq (h*m) (A+h*r) t)
    (small : r < m) (positive : 0 < e) (cap : e≤B)
    (children : ∀ i : Fin (B/m+1), 0 < r+m*i.val → r+m*i.val≤B → P (r+m*i.val)) : P e := by
  have eq := Nat.ModEq.mul_left_cancel' scale.ne' (Nat.ModEq.add_left_cancel' A (actual.trans witness.symm))
  have rm : e%m=r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt small] using eq
  let i : Fin (B/m+1) := ⟨e/m,Nat.lt_succ_of_le (Nat.div_le_div_right cap)⟩
  have value : r+m*i.val=e := by simpa only [i,← rm] using Nat.mod_add_div e m
  simpa only [value] using children i (value.symm ▸ positive) (value.symm ▸ cap)

end Erdos889.TriangularStep
#print axioms Erdos889.TriangularStep.row
#print axioms Erdos889.TriangularStep.enumerate
