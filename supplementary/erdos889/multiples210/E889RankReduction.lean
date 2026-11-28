import E889RankSieve
import E889MultiplesForty

/-! From modular certificates for the exponent to elimination of a least
missing prime, across the full range of a hypothetical larger solution. -/
namespace Erdos889.RankSieve
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

set_option exponentiation.threshold 700000

theorem force_prime {p n u bound : ℕ} (big : 330 < n) (sol : v_l 1 n = 1)
    (pp : p.Prime) (small : p ≤ 690000) (base : 2^u ≤ p)
    (cut : 650917 < u*(bound+1))
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    (checked : ∀ k : ℕ, 0<k → k<p → ∃ cs : List Certificate,
      cs.all (valid p (insert p k.primeFactors)) = true ∧ bound < forced cs) : p∣n := by
  by_contra miss
  let k := p - n%p
  have rem := Nat.mod_lt n pp.pos
  have nz : n%p ≠ 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have pos : 0<k := by dsimp [k]; omega
  have lt : k<p := by dsimp [k]; omega
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,show n%p+k=p by dsimp [k]; omega,Nat.mod_self]
  have sx : (n+k).primeFactors ⊆ insert p k.primeFactors := by
    intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have dq := Nat.dvd_of_mem_primeFactors hq
    by_cases eq : q=p
    · exact Finset.mem_insert.mpr (Or.inl eq)
    by_cases early : q ≤ k
    · have d := (Nat.dvd_add_iff_right (prior q pq (early.trans_lt lt))).mpr dq
      exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨pq,d,pos.ne'⟩))
    · exact (two_primes pos pp pq (Ne.symm eq) lt (by omega) hit dq sol).elim
  obtain ⟨cs,ok,large⟩ := checked k pos lt
  have fd := forced_dvd cs pos lt (Finset.mem_insert_self ..) sx (Finset.subset_insert ..) prior ok
  have nx : 0<n+k := Nat.add_pos_right _ pos
  have le := Nat.le_of_dvd (pp.factorization_pos_of_dvd nx.ne' hit) fd
  have c := (Multiples.further_solutions_40 big sol).2.1
  have ksmall : k < 2^650917 :=
    (lt.trans_le small).trans_le ((by decide : 690000 ≤ 2^20).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 20≤650917)))
  have size : n+k < 2^(650917+1) := by
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add c ksmall
  have e := Nat.le_of_dvd nx (Nat.ordProj_dvd (n+k) p)
  have exp : u*((n+k).factorization p) < 650917+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left base _).trans e).trans_lt size
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ exp))
    (cut.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (large.trans_le le))))

end Erdos889.RankSieve
#print axioms Erdos889.RankSieve.force_prime
