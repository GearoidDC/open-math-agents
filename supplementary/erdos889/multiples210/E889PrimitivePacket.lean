import E889PrimitiveCut
import E889ValuationPower

/-! A finite record packages a support, a power witness for every base, and
two primitive orders for an entire CRT class. -/
namespace Erdos889.PrimitivePacket
open Finset ResidueBranches

structure Power where
  d : ℕ
  q : ℕ
  R : ℕ
  exponent : ℕ
  rows : List (ℕ × ValuationPower.Witness)

def Power.bases (P : Power) : Finset ℕ := (P.rows.map Prod.fst).toFinset

def Power.witness (P : Power) (b : ℕ) : ValuationPower.Witness := (P.rows.lookup b).getD default

def Power.valid (D : ℕ) (P : Power) : Prop :=
  0<P.d ∧ P.d<P.q ∧ P.q.Prime ∧ 31≤P.q ∧ P.q∣D ∧ P.q∣P.R+P.d ∧ primorial P.d∣D ∧ D≠0 ∧
  0<P.exponent ∧ (∀ b ∈ P.bases, b.Prime) ∧ D.gcd (P.R+P.d) = (∏ b∈P.bases,b) ∧
  P.d.primeFactors⊆P.bases ∧ ∀ b ∈ P.bases, P.d.factorization b < P.exponent ∧
    ValuationPower.valid PreparedTables.book D (P.R+P.d) P.bases b (P.d.factorization b) P.exponent (P.witness b)

instance (D : ℕ) (P : Power) : Decidable (P.valid D) := by unfold Power.valid; infer_instance

theorem Power.shape {n D : ℕ} (P : Power) (ok : P.valid D) (res : Nat.ModEq D n P.R) (sol : v_l 1 n=1) :
    ∃ z, n+P.d=P.d*z^P.exponent := by
  obtain ⟨dp,fresh,pq,_,cover,hit,prior,nz,_,ps,gcd,includeD,test⟩ := ok
  have sup := GcdSupport.explicit sol res dp fresh pq cover hit prior nz P.bases ps gcd
  exact ValuationPower.of_residue res dp P.bases sup includeD P.witness test

structure Cell where
  power : Power
  left : ℕ
  right : ℕ

def valid (D : ℕ) (c : Cell) : Bool := decide (c.power.valid D ∧ c.left≠c.right) &&
  PrimitiveIndex.check D c.power.R c.power.d c.power.exponent c.left &&
  PrimitiveIndex.check D c.power.R c.power.d c.power.exponent c.right

theorem Cell.close {D : ℕ} (c : Cell) (ok : valid D c=true) : EmptyClass D c.power.R := by
  intro n _ sol res
  unfold valid at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨power,distinct⟩,left⟩,right⟩ := ok
  obtain ⟨z,shape⟩ := c.power.shape power res sol
  obtain ⟨dp,fresh,pq,size,cover,hit,_,_,mp,_⟩ := power
  exact PrimitiveIndex.obstruct_at_hit res dp pq fresh size cover hit mp shape sol distinct left right

theorem covered {D : ℕ} (cells : List Cell) (ok : cells.all (valid D) = true) :
    ∀ r ∈ cells.map (fun c => c.power.R), EmptyClass D r := by
  intro r mem
  obtain ⟨c,hm,rfl⟩ := List.mem_map.mp mem
  exact c.close (List.all_eq_true.mp ok c hm)

end Erdos889.PrimitivePacket
#print axioms Erdos889.PrimitivePacket.Cell.close
