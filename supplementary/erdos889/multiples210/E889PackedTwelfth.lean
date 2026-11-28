import E889PowerPanel

/-! A certificate of a twelfth-power shape at a CRT residue. -/
namespace Erdos889.PowerResidues
open Finset

structure Packet (t : ℕ) where
  d : ℕ
  q : ℕ
  R : ℕ
  base : Fin t → ℕ
  target : Fin t → ℕ
  three : Rows
  four : Rows

def table {t} (P : Packet t) (D m : ℕ) (rows : Rows) : Prop :=
  (∀ r ∈ rows, r.1∣D ∧ Nat.ModEq r.1 (P.R+P.d) r.2 ∧
      ∀ i, Nat.ModEq r.1 ((P.base i ^ TwelfthTree.power r.1 m)^m) 1) ∧
  ∀ v : Fin t → Fin m, fits m P.base (fun i => (v i).val) rows → ∀ i, (v i).val=P.target i%m

def good {t} (D : ℕ) (P : Packet t) : Prop :=
  0<P.d ∧ P.d<P.q ∧ P.q.Prime ∧ P.q∣D ∧ P.q∣P.R+P.d ∧ primorial P.d∣D ∧ D≠0 ∧
  Function.Injective P.base ∧
  (∀ b ∈ univ.image P.base, b.Prime) ∧ D.gcd (P.R+P.d) = (∏ b ∈ univ.image P.base, b) ∧
  P.d.primeFactors ⊆ univ.image P.base ∧ (∀ i, P.target i=P.d.factorization (P.base i)) ∧
  (∀ i, P.target i<12) ∧ table P D 3 P.three ∧ table P D 4 P.four

instance {t} (D : ℕ) (P : Packet t) : Decidable (good D P) := by
  unfold good table fits Function.Injective
  infer_instance

theorem Packet.shape {t D n : ℕ} (P : Packet t) (valid : good D P)
    (res : Nat.ModEq D n P.R) (sol : v_l 1 n=1) : ∃ z, n+P.d=P.d*z^12 := by
  obtain ⟨pos,lt,pq,dq,hit,pd,nz,inj,pr,prod,inc,known,tiny,h3,h4⟩ := valid
  have sup := GcdSupport.explicit sol res pos lt pq dq hit pd nz _ pr prod
  apply force_shape P.base inj pos res sup inc P.target known tiny
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact ⟨P.three,h3⟩
  · exact ⟨P.four,h4⟩

theorem Packet.close37 {t D : ℕ} (P : Packet t) (valid : good D P)
    (contains : 37∣D) (miss : ¬37∣P.R) (small : P.d≤30) : ResidueBranches.EmptyClass D P.R := by
  intro n big sol res
  obtain ⟨z,shape⟩ := P.shape valid res sol
  exact TwelfthTree.small37 res contains miss big sol valid.1 small shape

end Erdos889.PowerResidues
#print axioms Erdos889.PowerResidues.Packet.close37
