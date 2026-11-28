import E889MultiplesThirtySeven
import E889Prime31Global
import E889Composite421
import E889Interval449To499
import E889HighPanelB23087E5Verified
import E889HighPanelB23087E7Verified
import E889HighPanelB23087E11Verified

/-! Restrictions on the least missing prime after the prime-37 exclusion. -/
namespace Erdos889.GlobalFrontier

theorem through37 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) :
    ∃ p k : ℕ, p.Prime ∧ 41≤p ∧ p≤451793 ∧ p≠317 ∧ p≠421 ∧ p≠433 ∧
      (p<449 ∨ 499<p) ∧ p≠503 ∧ ¬p∣n ∧ (∀ q : ℕ, q.Prime → q<p → q∣n) ∧
      0<k ∧ k<p ∧ p∣n+k ∧ (n+k).primeFactors=insert p k.primeFactors ∧
      k.primeFactors.card≤6 ∧ (6500<p → p≤23087 → 385∣(n+k).factorization p) := by
  obtain ⟨p,k,pp,_,cap,h317,h433,_,h503,miss,first,kp,kl,hit,sx,six⟩ := through31 big sol
  have lower : 41≤p := by
    by_contra! small
    have tab : ∀ i : Fin 41, i.val.Prime → i.val∣7420738134810 := by decide +kernel
    exact miss ((tab ⟨p,small⟩ pp).trans (Multiples.all_primes_through_37 big sol))
  have h421 : p≠421 := by rintro rfl; exact miss (CompositeRank.P421.force big sol first)
  have outside : p<449 ∨ 499<p := by
    by_contra! inside
    exact miss (IntervalRank.B449To499.force big sol pp inside.1 inside.2 first)
  refine ⟨p,k,pp,lower,cap,h317,h421,h433,outside,h503,miss,first,kp,kl,hit,sx,six,?_⟩
  intro lo hi
  have five := HighPanel.B23087E5.five_divides sol pp lo hi kp kl hit first
  have seven := HighPanel.B23087E7.divides sol pp lo hi kp kl hit first
  have eleven := HighPanel.B23087E11.divides sol pp lo hi kp kl hit first
  omega

end Erdos889.GlobalFrontier
#print axioms Erdos889.GlobalFrontier.through37
