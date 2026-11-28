import E889PowerResidues
import E889TriangularStep
import E889PreparedTables

/-! Isolated weighted logarithm rows certify a common power of arbitrary order. -/
namespace Erdos889.ValuationPower
open Finset LogBook TriangularStep

structure Witness where
  scale : ℕ
  weights : List (ℕ×ℕ)
  deriving Inhabited

def valid (book : Book) (D T : ℕ) (bs : Finset ℕ) (b e m : ℕ) (w : Witness) : Prop :=
  let N := w.scale*m
  0<w.scale ∧ b∈bs ∧
  (∀ i ∈ w.weights.toFinset, i.1<book.size ∧ i.1.Prime ∧ i.1∣D ∧ N∣i.2*(i.1-1) ∧
    ¬i.1∣T ∧ ∀ a ∈ bs, ¬i.1∣a) ∧
  (∀ a ∈ bs, Nat.ModEq N (total book w.weights a) (if a=b then w.scale else 0)) ∧
  Nat.ModEq N (total book w.weights T) (w.scale*e)

instance (book : Book) (D T : ℕ) (bs : Finset ℕ) (b e m : ℕ) (w : Witness) :
    Decidable (valid book D T bs b e m w) := by unfold valid; infer_instance

theorem coordinate {book : Book} (trust : Trusted book) {D T x b e m : ℕ}
    {bs : Finset ℕ} {w : Witness} (rdy : valid book D T bs b e m w)
    (xp : 0<x) (res : Nat.ModEq D x T) (sup : x.primeFactors⊆bs) :
    Nat.ModEq m (x.factorization b) e := by
  obtain ⟨pos,hb,rows,coeffs,rhs⟩ := rdy
  have eq := normalized trust bs w.weights (fun a => if a=b then w.scale else 0)
    xp sup res rows coeffs rhs
  apply Nat.ModEq.mul_left_cancel' pos.ne'
  simpa [ite_mul,hb] using eq

theorem of_residue {D R n d m : ℕ} (res : Nat.ModEq D n R) (pos : 0<d)
    (bs : Finset ℕ) (sup : (n+d).primeFactors=bs) (includes : d.primeFactors⊆bs)
    (ws : ℕ → Witness)
    (certs : ∀ b ∈ bs, d.factorization b < m ∧
      valid PreparedTables.book D (R+d) bs b (d.factorization b) m (ws b)) :
    ∃ z, n+d=d*z^m := by
  have xp := Nat.add_pos_right n pos
  apply PowerResidues.reconstruct xp.ne' pos.ne' (sup ▸ includes)
  intro b hb
  obtain ⟨small,rdy⟩ := certs b (sup ▸ hb)
  exact Eq.trans (coordinate PreparedTables.trusted rdy xp (res.add_right d) sup.le) (Nat.mod_eq_of_lt small)

end Erdos889.ValuationPower
#print axioms Erdos889.ValuationPower.of_residue
