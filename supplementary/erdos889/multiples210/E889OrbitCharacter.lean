import E889HighPanelCharacters
import Mathlib.FieldTheory.Finite.Basic

/-! Verify a character table by one multiplication along each edge of a generator orbit. -/
namespace Erdos889.OrbitCharacter

private theorem orbit {q : ℕ} [Fact q.Prime] {g : ZMod q} (nz : g≠0)
    (full : orderOf g=q-1) (a : ZMod q) (ha : a≠0) : ∃ i : ℕ, g^i=a := by
  let f : Option (Fin (q-1)) → ZMod q := fun v => v.elim 0 fun i => g^i.val
  have inj : Function.Injective f := by
    intro u v eq
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => exact (pow_ne_zero j.val nz eq.symm).elim
    | some i =>
      cases v with
      | none => exact (pow_ne_zero i.val nz eq).elim
      | some j =>
        have h : i.val=j.val := pow_injOn_Iio_orderOf (full.symm ▸ i.isLt) (full.symm ▸ j.isLt) eq
        exact congrArg some (Fin.ext h)
  have card : Fintype.card (Option (Fin (q-1)))=Fintype.card (ZMod q) := by
    rw [Fintype.card_option,Fintype.card_fin,ZMod.card]
    have := (Fact.out : q.Prime).pos
    omega
  obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 a
  cases u with
  | none => exact (ha hu.symm).elim
  | some i => exact ⟨i.val,hu⟩

theorem observed {q ell t : ℕ} [Fact q.Prime] {g z : ZMod q} (nz : g≠0)
    (full : orderOf g=q-1) (root : g^t=z) (period : z^ell=1)
    (c : ZMod q → ℕ) (one : c 1=0)
    (advance : ∀ a : ZMod q, a≠0 → c (a*g)=(c a+1)%ell)
    (a : ZMod q) (ha : a≠0) : a^t=z^(c a) := by
  have reduce (e : ℕ) : z^(e%ell)=z^e := by
    conv_rhs => rw [←Nat.mod_add_div e ell,pow_add,pow_mul,period,one_pow,mul_one]
  obtain ⟨i,rfl⟩ := orbit nz full a ha
  clear ha
  induction i with
  | zero => simp [one]
  | succ i ih =>
    rw [pow_succ,advance _ (pow_ne_zero _ nz),reduce,mul_pow,ih,root,pow_succ]

end Erdos889.OrbitCharacter
#print axioms Erdos889.OrbitCharacter.observed
