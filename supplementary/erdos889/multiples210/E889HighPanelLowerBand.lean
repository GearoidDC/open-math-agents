import E889HighPanelB23087E5Verified
import E889HighPanelB23087E7Verified
import E889HighPanelB23087E11Verified
import E889HighPanelB23087E13Verified
import E889HighPanelB23087E17Verified
import Mathlib.NumberTheory.Primorial

/-! None of the primes between 6500 and 23087 can be the least prime
missing from a solution above 330. -/
namespace Erdos889.HighPanel

theorem first_hit_impossible {n p k : ℕ} (big : 330<n) (sol : v_l 1 n=1) (pp : p.Prime)
    (lo : 6500<p) (hi : p≤23087) (kp : 0<k) (kl : k<p) (hit : p∣n+k)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) : False := by
  apply ProjectiveSieve.band_obstruction big sol pp lo (by omega) kl hit
  intro ell mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact B23087E5.five_divides sol pp lo hi kp kl hit prior
  · exact B23087E7.divides sol pp lo hi kp kl hit prior
  · exact B23087E11.divides sol pp lo hi kp kl hit prior
  · exact B23087E13.divides sol pp lo hi kp kl hit prior
  · exact B23087E17.divides sol pp lo hi kp kl hit prior

theorem lower_band {n p : ℕ} (big : 330<n) (sol : v_l 1 n=1) (pp : p.Prime)
    (lo : 6500<p) (hi : p≤23087) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) : p∣n := by
  by_contra missing
  let k := p-n%p
  have rem := Nat.mod_lt n pp.pos
  have pos : n%p≠0 := fun h => missing (Nat.dvd_of_mod_eq_zero h)
  have kp : 0<k := by dsimp [k]; omega
  have kl : k<p := by dsimp [k]; omega
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt kl,show n%p+k=p by dsimp [k]; omega,Nat.mod_self]
  exact first_hit_impossible big sol pp lo hi kp kl hit prior

theorem extend_primorial {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (small : primorial 6500∣n) : primorial 23087∣n := by
  have all (p : ℕ) : p.Prime → p≤23087 → p∣n := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro pp hi
      by_cases base : p≤6500
      · exact (pp.dvd_primorial_iff.mpr base).trans small
      · exact lower_band big sol pp (by omega) hi (fun q pq lt => ih q lt pq (lt.le.trans hi))
  have incl : Nat.primesLE 23087 ⊆ n.primeFactors := by
    intro p mem
    obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp mem
    exact pp.mem_primeFactors (all p pp le) (by omega)
  exact (Finset.prod_dvd_prod_of_subset _ _ id incl).trans (Nat.prod_primeFactors_dvd n)

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.lower_band
#print axioms Erdos889.HighPanel.extend_primorial
