import E889GlobalFrontier
import E889MultiplesThirtyOne
import E889MidRank449

/-! The least missing prime of a solution larger than 330. -/
namespace Erdos889.GlobalFrontier

theorem through31 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) :
    ∃ p k : ℕ, p.Prime ∧ 37≤p ∧ p≤451793 ∧ p≠317 ∧ p≠433 ∧ p≠449 ∧ p≠503 ∧
      ¬p∣n ∧ (∀ q : ℕ, q.Prime → q<p → q∣n) ∧ 0<k ∧ k<p ∧ p∣n+k ∧
      (n+k).primeFactors = insert p k.primeFactors ∧ k.primeFactors.card≤6 := by
  obtain ⟨p,k,pp,_,cap,h317,h433,h503,miss,first,pos,lt,hit,supp,six,_⟩ := form big sol
  have lower : 37≤p := by
    by_contra! small
    have tab : ∀ i : Fin 37, i.val.Prime → i.val∣200560490130 := by decide +kernel
    exact miss ((tab ⟨p,small⟩ pp).trans (Multiples.all_primes_through_31 big sol))
  have h449 : p≠449 := by rintro rfl; exact miss (MidRank.P449.force big sol first)
  exact ⟨p,k,pp,lower,cap,h317,h433,h449,h503,miss,first,pos,lt,hit,supp,six⟩

end Erdos889.GlobalFrontier
#print axioms Erdos889.GlobalFrontier.through31
