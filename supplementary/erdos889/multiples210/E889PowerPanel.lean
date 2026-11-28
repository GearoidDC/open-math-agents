import E889PowerResidues
import Mathlib.Algebra.BigOperators.ModEq

/-! Congruences for arbitrary finite supports. A finite character table
controls every valuation at once. -/
namespace Erdos889.PowerResidues
open Finset

abbrev Rows := List (ℕ × ℕ)

def fits {t : ℕ} (m : ℕ) (base : Fin t → ℕ) (es : Fin t → ℕ) (rows : Rows) : Prop :=
  ∀ r ∈ rows, Nat.ModEq r.1 (∏ i, (base i ^ TwelfthTree.power r.1 m) ^ es i)
    (r.2 ^ TwelfthTree.power r.1 m)

theorem read_panel {t x D T m : ℕ} (base : Fin t → ℕ) (inj : Function.Injective base)
    (sup : x.primeFactors=univ.image base) (xp : x≠0) (res : Nat.ModEq D x T) (rows : Rows)
    (ready : ∀ r ∈ rows, r.1∣D ∧ Nat.ModEq r.1 T r.2 ∧
      ∀ i, Nat.ModEq r.1 ((base i ^ TwelfthTree.power r.1 m)^m) 1) :
    fits m base (fun i => x.factorization (base i)%m) rows := by
  have product := Nat.prod_factorization_pow_eq_self xp
  change (∏ b ∈ x.primeFactors, b^x.factorization b)=x at product
  rw [sup,Finset.prod_image (fun _ _ _ _ h => inj h)] at product
  intro r hr
  obtain ⟨dv,target,period⟩ := ready r hr
  let h := TwelfthTree.power r.1 m
  have actual := ((res.of_dvd dv).trans target).pow h
  rw [←product,←Finset.prod_pow] at actual
  apply Nat.ModEq.trans _ actual
  apply Nat.ModEq.prod
  intro i _
  rw [pow_right_comm (base i) (x.factorization (base i)) h]
  exact NeighborSquare.periodic (period i) _

theorem force_shape {t n D R d : ℕ} (base : Fin t → ℕ) (inj : Function.Injective base)
    (pos : 0<d) (res : Nat.ModEq D n R) (sup : (n+d).primeFactors=univ.image base)
    (inc : d.primeFactors ⊆ univ.image base) (target : Fin t → ℕ)
    (known : ∀ i, target i = d.factorization (base i)) (tiny : ∀ i, target i < 12)
    (panels : ∀ m ∈ ([3,4] : List ℕ), ∃ rows : Rows,
      (∀ r ∈ rows, r.1∣D ∧ Nat.ModEq r.1 (R+d) r.2 ∧
        ∀ i, Nat.ModEq r.1 ((base i ^ TwelfthTree.power r.1 m)^m) 1) ∧
      ∀ v : Fin t → Fin m, fits m base (fun i => (v i).val) rows →
        ∀ i, (v i).val = target i%m) : ∃ z, n+d=d*z^12 := by
  have xp : n+d ≠ 0 := by omega
  apply reconstruct xp pos.ne' (sup ▸ inc)
  intro b hb
  rw [sup] at hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
  rw [←known]
  have eq (m : ℕ) (positive : 0 < m) (mem : m ∈ ([3,4] : List ℕ)) :
      (n+d).factorization (base i)%m=target i%m := by
    obtain ⟨rows,rdy,tab⟩ := panels m mem
    let v (j : Fin t) : Fin m := ⟨(n+d).factorization (base j)%m,Nat.mod_lt _ positive⟩
    exact tab v (read_panel base inj sup xp (res.add_right d) rows rdy) i
  exact TwelfthTree.merge_residue (tiny i) (eq 3 (by decide) (by decide)) (eq 4 (by decide) (by decide))

end Erdos889.PowerResidues
#print axioms Erdos889.PowerResidues.force_shape
