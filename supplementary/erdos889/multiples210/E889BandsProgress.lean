import E889Prime37Global
import E889PackedCycloP67
import E889PackedCycloP83
import E889Conditional307
import E889Conditional311
import E889Conditional313
import E889Conditional337
import E889Conditional331
import E889Interval431To443
import E889HighPanelLowerBand

/-! Combined unrestricted exclusions of least missing primes. -/
namespace Erdos889.GlobalFrontier

theorem bands {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) :
    ∃ p k : ℕ, p.Prime ∧ 41≤p ∧ p≤451793 ∧ p≠67 ∧ p≠83 ∧ p≠503 ∧
      (p<307 ∨ 337<p) ∧ (p<421 ∨ 499<p) ∧ (p≤6500 ∨ 23087<p) ∧
      ¬p∣n ∧ (∀ q : ℕ, q.Prime → q<p → q∣n) ∧ 0<k ∧ k<p ∧ p∣n+k ∧
      (n+k).primeFactors=insert p k.primeFactors ∧ k.primeFactors.card≤6 := by
  obtain ⟨p,k,pp,lo,hi,h317,h421,_,mid,h503,miss,first,kp,kl,hit,sx,six,_⟩ := through37 big sol
  have h67 : p≠67 := by rintro rfl; exact miss (PackedCyclo.P67.force big sol first)
  have h83 : p≠83 := by rintro rfl; exact miss (PackedCyclo.P83.force big sol first)
  have low : p<307 ∨ 337<p := by
    by_contra! h
    have tab : ∀ i : Fin 31, (307+i.val).Prime →
        307+i.val∈([307,311,313,317,331,337] : List ℕ) := by decide +kernel
    have vals := tab ⟨p-307,by omega⟩
    simp only [show 307+(p-307)=p by omega] at vals
    have mem := vals pp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact miss (ConditionalFirst.P307.force big sol first)
    · exact miss (ConditionalFirst.P311.force big sol first)
    · exact miss (ConditionalFirst.P313.force big sol first)
    · exact h317 rfl
    · exact miss (ConditionalFirst.P331.force big sol first)
    · exact miss (ConditionalFirst.P337.force big sol first)
  have middle : p<421 ∨ 499<p := by
    by_contra! h
    have h431 : ¬(431≤p ∧ p≤443) := fun w => miss (IntervalRank.B431To443.force big sol pp w.1 w.2 first)
    have t : ∀ i : Fin 28, (421+i.val).Prime → 421+i.val=421 ∨ 431≤421+i.val ∧ 421+i.val≤443 := by decide +kernel
    have inside := t ⟨p-421,by omega⟩
    simp only [show 421+(p-421)=p by omega] at inside
    exact (inside pp).elim h421 h431
  have high : p≤6500 ∨ 23087<p := by
    by_contra! h
    exact miss (HighPanel.lower_band big sol pp h.1 h.2 first)
  exact ⟨p,k,pp,lo,hi,h67,h83,h503,low,middle,high,miss,first,kp,kl,hit,sx,six⟩

end Erdos889.GlobalFrontier
#print axioms Erdos889.GlobalFrontier.bands
