import E889CycloGeometry
import E889ResidueBranches

/-! Certified quadratic-character tests for each squarefree part of a
potentially smooth cyclotomic factor. -/
namespace Erdos889.CycloPanel
open CycloGeometry Finset

structure Panel where
  bases : List ℕ
  witnesses : List (ℕ×ℕ)

def supportOK (D R d : ℕ) (second : Bool) (s : Finset ℕ) : Bool := decide
  (∀ p : Fin (2*d+1), p.val.Prime → (p.val∣D → p.val∣R+2*d) →
    ∀ i : Fin p.val, (p.val∣D → Nat.ModEq p.val (d*i.val^12) (R+d)) →
      value second p.val i.val = 0 → p.val∈s)

def rowOK (D R d : ℕ) (second : Bool) (s : Finset ℕ) (row : ℕ×ℕ) : Bool :=
  let q := row.2
  let t := (q-1)/2
  decide (q.Prime ∧ 2*t=q-1 ∧ q∣D ∧ q∉s ∧ ∀ i : Fin q,
    Nat.ModEq q (d*i.val^12) (R+d) → value second q i.val ≠ 0 →
    ¬Nat.ModEq q ((value second q i.val)^t) (row.1^t))

def check (D R d : ℕ) (second : Bool) (panel : Panel) : Bool :=
  let s := panel.bases.toFinset
  supportOK D R d second s &&
    (decide (s ⊆ {2}) ||
      (decide (∀ t∈s.powerset, t.Nonempty → ∃ w∈panel.witnesses, w.1=∏ p∈t,p) &&
        panel.witnesses.all (rowOK D R d second s)))

private theorem odd_divisor {z w : ℕ} (large : 1<z) (hw : w+1=z^4) (second : Bool) :
    ∃ p, Nat.Prime p ∧ p∣factor second w ∧ p≠2 := by
  have pow : 16≤z^4 := Nat.pow_le_pow_left large 4
  have big : 2<factor second w := by cases second <;> simp [factor] <;> omega
  have nonFour : ¬4∣factor second w := by
    cases second
    · change ¬4∣w+2
      rw [show w+2=z^4+1 by omega]
      have tb : ∀ i : Fin 4, (i.val^4+1)%4≠0 := by decide
      exact fun h => tb ⟨_,Nat.mod_lt _ (by decide)⟩
        ((((Nat.mod_modEq z 4).pow 4).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr h))
    · change ¬4∣w^2+w+1
      have tb : ∀ i : Fin 4, (i.val^2+i.val+1)%4≠0 := by decide
      exact fun h => tb ⟨_,Nat.mod_lt _ (by decide)⟩
        (((((Nat.mod_modEq w 4).pow 2).add (Nat.mod_modEq w 4)).add_right 1).trans
          (Nat.modEq_zero_iff_dvd.mpr h))
  by_cases two : 2∣factor second w
  · obtain ⟨v,h⟩ := two
    obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (show v≠1 by omega)
    refine ⟨p,pp,h ▸ dvd_mul_of_dvd_right dv 2,?_⟩
    rintro rfl
    exact nonFour (h ▸ Nat.mul_dvd_mul_left 2 dv)
  · obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (show factor second w≠1 by omega)
    exact ⟨p,pp,dv,fun e => two (e ▸ dv)⟩

theorem prime_of_check {D R d n z w : ℕ} (res : Nat.ModEq D n R) (large : 1<z)
    (shape : n+d=d*z^12) (hw : w+1=z^4) (second : Bool) (panel : Panel)
    (div : factor second w∣n+2*d) (ok : check D R d second panel = true) :
    ∃ p, Nat.Prime p ∧ p∣factor second w ∧ 2*d<p := by
  by_contra! none
  let F := factor second w
  let s := panel.bases.toFinset
  unfold check at ok
  obtain ⟨small,cases⟩ := Bool.and_eq_true_iff.mp ok
  have toRow (q : ℕ) (dvd : q∣D) : Nat.ModEq q (d*(z%q)^12) (R+d) := by
    have norm := ((Nat.mod_modEq z q).pow 12).mul_left d
    rw [←shape] at norm
    exact norm.trans ((res.of_dvd dvd).add_right d)
  have inS (p : ℕ) (pp : p.Prime) (dp : p∣F) : p∈s := by
    have h : ∀ i : Fin (2*d+1), i.val.Prime → (i.val∣D → i.val∣R+2*d) →
        ∀ j : Fin i.val, (i.val∣D → Nat.ModEq i.val (d*j.val^12) (R+d)) →
        value second i.val j.val=0 → i.val∈s := of_decide_eq_true small
    have low := none p pp dp
    apply h ⟨p,by omega⟩ pp _ ⟨z%p,Nat.mod_lt _ pp.pos⟩ (toRow p)
    · have v := (reduced second pp.pos hw).trans (Nat.modEq_zero_iff_dvd.mpr dp)
      exact (Nat.mod_eq_of_lt (Nat.mod_lt _ pp.pos)).symm.trans v
    · intro pd
      exact Nat.modEq_zero_iff_dvd.mp (((res.of_dvd pd).add_right (2*d)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dp.trans div)))
  rcases Bool.or_eq_true_iff.mp cases with tiny|full
  · obtain ⟨p,pp,dp,ne⟩ := odd_divisor large hw second
    have incl : s ⊆ {2} := of_decide_eq_true tiny
    exact ne (Finset.mem_singleton.mp (incl (inS p pp dp)))
  obtain ⟨cover,verified⟩ := Bool.and_eq_true_iff.mp full
  have pos : 0<F := by cases second <;> dsimp [F,factor] <;> omega
  obtain ⟨t,sub,y,eq⟩ := squarefree_part F pos inS
  by_cases empty : t=∅
  · rw [empty,Finset.prod_empty,one_mul] at eq
    exact no_square large hw second y eq
  have has : ∀ t ∈ s.powerset, t.Nonempty → ∃ w ∈ panel.witnesses, w.1=∏ p∈t,p := of_decide_eq_true cover
  obtain ⟨row,mem,rprod⟩ := has t sub (Finset.nonempty_iff_ne_empty.mpr empty)
  have rowTest := List.all_eq_true.mp verified row mem
  unfold rowOK at rowTest
  obtain ⟨pq,order,dq,out,forbid⟩ := of_decide_eq_true rowTest
  rw [←rprod] at eq
  have unitF : ¬row.2∣F := fun h => out (inS _ pq h)
  have uy : ¬row.2∣y := fun h => unitF (eq ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide : 2≠0)) _)
  have powy := Nat.ModEq.pow_card_sub_one_eq_one pq (pq.coprime_iff_not_dvd.mpr uy).symm
  have reducedF := reduced second pq.pos hw
  have nonzero : value second row.2 (z%row.2) ≠ 0 := by
    intro h
    rw [h] at reducedF
    exact unitF (Nat.modEq_zero_iff_dvd.mp reducedF.symm)
  have char : Nat.ModEq row.2 (F^((row.2-1)/2)) (row.1^((row.2-1)/2)) := by
    rw [eq,mul_pow,←pow_mul,order]
    simpa only [mul_one] using powy.mul_left (row.1^((row.2-1)/2))
  exact forbid ⟨z%row.2,Nat.mod_lt _ pq.pos⟩ (toRow _ dq) nonzero ((reducedF.pow _).trans char)

end Erdos889.CycloPanel
#print axioms Erdos889.CycloPanel.prime_of_check
