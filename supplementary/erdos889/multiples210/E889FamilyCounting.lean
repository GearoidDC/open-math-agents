import E889OffsetCount

/-! Counting first-offset families using the two exceptional offsets of rank seven. -/

namespace Erdos889.FamilyCounting

private theorem card_biUnion_bound (s : Finset ℕ) (f : ℕ → Finset ℕ) {n m : ℕ}
    (hs : s.card ≤ n) (hf : ∀ i ∈ s, (f i).card ≤ m) : (s.biUnion f).card ≤ n*m := by
  calc
    _ ≤ ∑ i ∈ s, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hf
    _ = s.card * m := by simp
    _ ≤ n * m := Nat.mul_le_mul_right m hs

theorem card_lt_ten_pow_fifty_three (fam : ℕ → ℕ → Finset ℕ)
    (hcard : ∀ p k s, k.primeFactors.card ≤ s → (fam p k).card ≤ 650918^(s+1))
    (ps : Finset ℕ) (hps : ∀ p ∈ ps, p ≤ 690000) (hc : ps.card ≤ 690001) :
    (ps.biUnion (fun p => (Finset.Ico 1 p).biUnion (fam p))).card < 10^53 := by
  have row (p : ℕ) (hp : p ∈ ps) :
      ((Finset.Ico 1 p).biUnion (fam p)).card ≤ 690000*650918^7 + 650918^8 + 650918^8 := by
    let regular := (Finset.Ico 1 p).filter (fun k => k ≠ 510510 ∧ k ≠ 570570)
    have hsub : (Finset.Ico 1 p).biUnion (fam p) ⊆
        regular.biUnion (fam p) ∪ fam p 510510 ∪ fam p 570570 := by
      intro a ha
      obtain ⟨k,hk,ha⟩ := Finset.mem_biUnion.mp ha
      by_cases h1 : k = 510510
      · subst k
        exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      by_cases h2 : k = 570570
      · subst k
        exact Finset.mem_union_right _ ha
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_filter.mpr ⟨hk,h1,h2⟩,ha⟩))
    have hsize : regular.card ≤ 690000 := by
      have h : regular.card ≤ (Finset.Ico 1 p).card := Finset.card_le_card (Finset.filter_subset ..)
      rw [Nat.card_Ico] at h
      exact h.trans ((Nat.sub_le _ _).trans (hps p hp))
    have hreg := card_biUnion_bound regular (fam p) (m := 650918^7) hsize (by
      intro k hk
      obtain ⟨hI,h1,h2⟩ := Finset.mem_filter.mp hk
      apply hcard p k 6
      by_contra! h
      exact (OffsetCount.seven_exceptions ((Finset.mem_Ico.mp hI).2.le.trans (hps p hp)) h).elim h1 h2)
    have hL := hcard p 510510 7 (OffsetCount.card_le_seven (by decide))
    have hR := hcard p 570570 7 (OffsetCount.card_le_seven (by decide))
    have hA := Finset.card_union_le (regular.biUnion (fam p)) (fam p 510510)
    have hB := Finset.card_union_le (regular.biUnion (fam p) ∪ fam p 510510) (fam p 570570)
    exact (Finset.card_le_card hsub).trans (hB.trans (Nat.add_le_add
      (hA.trans (Nat.add_le_add hreg hL)) hR))
  exact (card_biUnion_bound ps _ hc row).trans_lt (by decide +kernel)

end Erdos889.FamilyCounting

#print axioms Erdos889.FamilyCounting.card_lt_ten_pow_fifty_three
