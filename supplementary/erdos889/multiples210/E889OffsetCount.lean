import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bound on the number of different prime divisors in a small first offset. -/
namespace Erdos889.OffsetCount

private def first : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | _ => 19

private theorem rank_table : ∀ i : Fin 8, ((Finset.range (first i)).filter Nat.Prime).card = i.val := by
  decide +kernel

private theorem ranked_prod_le {k r : ℕ} (pos : 0 < k)
    (B : Fin r → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (allowed : ∀ p ∈ k.primeFactors, P p)
    (rank : ∀ i, ((Finset.range (B i)).filter P).card ≤ i.val)
    (enough : r ≤ k.primeFactors.card) : (∏ i : Fin r, B i) ≤ k := by
  obtain ⟨s,subset,hsize⟩ := Finset.exists_subset_card_eq enough
  let e := s.orderEmbOfFin hsize
  have mem (i : Fin r) : e i ∈ k.primeFactors := subset (s.orderEmbOfFin_mem hsize i)
  have lower (i : Fin r) : B i ≤ e i := by
    by_contra! lt
    let inc (j : Fin (i.val+1)) : Fin r := ⟨j.val,by omega⟩
    let f (j : Fin (i.val+1)) := e (inc j)
    have maps (j : Fin (i.val+1)) (_ : j ∈ Finset.univ) :
        f j ∈ (Finset.range (B i)).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((e.monotone (show inc j ≤ i by
        change j.val ≤ i.val; omega)).trans_lt lt), allowed _ (mem (inc j))⟩
    have count := Finset.card_le_card_of_injOn f maps (by
      intro a _ b _ eq
      exact Fin.ext (congrArg (fun t : Fin r => t.val) (e.injective eq)))
    have bound := rank i
    rw [Finset.card_univ,Fintype.card_fin] at count
    omega
  have prod_eq : (∏ i : Fin r, e i) = ∏ p ∈ s, p := by
    calc
      _ = ∏ p ∈ Finset.univ.map (s.orderEmbOfFin hsize).toEmbedding, p := by rw [Finset.prod_map]; rfl
      _ = _ := by rw [s.map_orderEmbOfFin_univ hsize]
  calc
    (∏ i : Fin r, B i) ≤ ∏ i : Fin r, e i := Finset.prod_le_prod' (fun i _ => lower i)
    _ = ∏ p ∈ s, p := prod_eq
    _ ≤ k := Nat.le_of_dvd pos ((Finset.prod_dvd_prod_of_subset s k.primeFactors id subset).trans
      (Nat.prod_primeFactors_dvd k))

private theorem primorial_le {k r : ℕ} (pos : 0 < k) (r8 : r ≤ 8)
    (enough : r ≤ k.primeFactors.card) : (∏ i : Fin r, first i) ≤ k :=
  ranked_prod_le pos (fun i => first i) Nat.Prime (fun _ => Nat.prime_of_mem_primeFactors)
    (fun i => (rank_table ⟨i.val,by omega⟩).le) enough

theorem card_le_seven {k : ℕ} (hk : k < 2^20) : k.primeFactors.card ≤ 7 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp
  by_contra! h
  have hh := primorial_le pos (r:=8) (by decide) h
  have numeral : (∏ i : Fin 8, first i) = 9699690 := by decide +kernel
  rw [numeral] at hh
  omega

theorem card_le_six {k : ℕ} (hk : k < 510510) : k.primeFactors.card ≤ 6 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp
  by_contra! h
  have hh := primorial_le pos (r:=7) (by decide) h
  have numeral : (∏ i : Fin 7, first i) = 510510 := by decide +kernel
  rw [numeral] at hh
  omega

private def skip13 (i : Fin 7) : ℕ := if i.val < 5 then first i else first (i.val+1)

private theorem skip_rank : ∀ q : Fin 14, q.val.Prime → ∀ i : Fin 7,
    ((Finset.range (skip13 i)).filter (fun p => p.Prime ∧ p ≠ q.val)).card ≤ i.val := by
  decide +kernel

private theorem small_table : ∀ i : Fin 23, 7 ≤ (30030*i.val).primeFactors.card →
    30030*i.val = 510510 ∨ 30030*i.val = 570570 := by decide +kernel

theorem seven_exceptions {k : ℕ} (hk : k ≤ 690000) (hseven : 7 ≤ k.primeFactors.card) :
    k = 510510 ∨ k = 570570 := by
  have pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · simp at hseven
    · exact h
  have divides (q : Fin 14) (hq : q.val.Prime) : q.val ∣ k := by
    by_contra h
    have allowed (p : ℕ) (hp : p ∈ k.primeFactors) : p.Prime ∧ p ≠ q.val := by
      refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
      rintro rfl
      exact h (Nat.dvd_of_mem_primeFactors hp)
    have hh := ranked_prod_le pos skip13 (fun p => p.Prime ∧ p ≠ q.val) allowed
      (skip_rank q hq) hseven
    have val : (∏ i : Fin 7, skip13 i) = 746130 := by decide +kernel
    omega
  have subset : (30030 : ℕ).primeFactors ⊆ k.primeFactors := by
    intro p hp
    have small : ∀ p ∈ (30030 : ℕ).primeFactors, p < 14 := by decide +kernel
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      divides ⟨p,small p hp⟩ (Nat.prime_of_mem_primeFactors hp),Nat.ne_of_gt pos⟩
  have d := (Finset.prod_dvd_prod_of_subset _ _ id subset).trans (Nat.prod_primeFactors_dvd k)
  have val : (∏ p ∈ (30030 : ℕ).primeFactors, id p) = 30030 := by decide +kernel
  rw [val] at d
  obtain ⟨i,rfl⟩ := d
  exact small_table ⟨i,by omega⟩ hseven

end Erdos889.OffsetCount

#print axioms Erdos889.OffsetCount.card_le_seven
#print axioms Erdos889.OffsetCount.card_le_six
#print axioms Erdos889.OffsetCount.seven_exceptions
