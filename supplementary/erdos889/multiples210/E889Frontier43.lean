import E889MultiplesFortyThree
import E889BandsProgress
import E889FirstInterval307To499

/-! Remaining possibilities for the first prime missing from a larger solution. -/
namespace Erdos889.GlobalFrontier

theorem through43 {n : ℕ} (big : 330 < n) (sol : v_l 1 n = 1) :
    ∃ p k : ℕ, p.Prime ∧ 47 ≤ p ∧ p ≤ 451793 ∧ p ≠ 67 ∧ p ≠ 83 ∧ p ≠ 503 ∧
      (p < 307 ∨ 499 < p) ∧ (p ≤ 6500 ∨ 23087 < p) ∧ ¬p ∣ n ∧
      (∀ q : ℕ, q.Prime → q < p → q ∣ n) ∧ 0 < k ∧ k < p ∧ p ∣ n+k ∧
      (n+k).primeFactors = insert p k.primeFactors ∧ k.primeFactors.card ≤ 6 := by
  obtain ⟨p,k,pp,_,cap,h67,h83,h503,_,_,high,miss,first,kp,kl,hit,support,six⟩ :=
    bands big sol
  have lower : 47 ≤ p := by
    by_contra! small
    have primes : ∀ i : Fin 47, i.val.Prime → i.val ∣ 13082761331670030 := by decide +kernel
    exact miss ((primes ⟨p,small⟩ pp).trans (Multiples.all_primes_through_43 big sol))
  have gap : p < 307 ∨ 499 < p := by
    by_contra! inside
    exact miss (FirstInterval307To499.force big sol pp inside.1 inside.2 first)
  exact ⟨p,k,pp,lower,cap,h67,h83,h503,gap,high,miss,first,kp,kl,hit,support,six⟩

end Erdos889.GlobalFrontier
#print axioms Erdos889.GlobalFrontier.through43
