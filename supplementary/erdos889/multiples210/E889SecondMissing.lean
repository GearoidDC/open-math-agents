import E889MultiplesForty

/-! A second missing prime supplies a different factorization of the same
candidate. All prime bases in that second factorization are determined by
the two first offsets. -/
namespace Erdos889.SecondMissing
open Finset
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

/-- At any recorded first hit the prime support is determined by the
residues of n at all primes up to its offset. -/
theorem recursive_support {n q j : ℕ} (sol : v_l 1 n=1) (pq : q.Prime)
    (jp : 0<j) (jq : j<q) (hit : q∣n+j) :
    (n+j).primeFactors = insert q (j.primesLE.filter (fun a => a∣n+j)) := by
  ext a
  by_cases eq : a=q
  · subst a
    simp [pq.mem_primeFactors hit (by omega : n+j≠0)]
  simp only [Finset.mem_insert, eq, false_or, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · intro h
    obtain ⟨pa,da,_⟩ := Nat.mem_primeFactors.mp h
    have small : a≤j := by
      by_contra! large
      exact two_primes jp pq pa (Ne.symm eq) jq large hit da sol
    exact ⟨⟨small,pa⟩,da⟩
  · rintro ⟨⟨_,pa⟩,da⟩
    exact pa.mem_primeFactors da (by omega)

theorem support {n p r k j : ℕ} (sol : v_l 1 n=1) (pp : p.Prime) (pr : r.Prime)
    (order : p<r) (kp : 0<k) (kl : k<p) (jp : 0<j) (jl : j<r)
    (first : p∣n+k) (next : r∣n+j)
    (prior : ∀ a : ℕ, a.Prime → a<r → a≠p → a∣n) :
    j≠k ∧ (n+j).primeFactors = insert r (j.primeFactors.erase p ∪
      (if Nat.ModEq p j k then {p} else ∅)) := by
  have old : p∣n+j ↔ Nat.ModEq p j k := by
    have h := Nat.modEq_zero_iff_dvd.mpr first
    constructor
    · intro d
      exact Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr d).trans h.symm)
    · intro he
      exact Nat.modEq_zero_iff_dvd.mp ((he.add_left n).trans h)
  constructor
  · rintro rfl
    exact two_primes kp pp pr order.ne kl jl first next sol
  · ext a
    by_cases ar : a=r
    · subst a
      simp [pr.mem_primeFactors next (by omega : n+j≠0)]
    by_cases ap : a=p
    · subst a
      by_cases d : Nat.ModEq p j k
      · simp [d,pp.mem_primeFactors (old.mpr d) (by omega : n+j≠0)]
      · have no : p ∉ (n+j).primeFactors := fun h => d (old.mp (Nat.dvd_of_mem_primeFactors h))
        simp [d,no,ar]
    have other : a ∈ (n+j).primeFactors ↔ a ∈ j.primeFactors := by
      constructor
      · intro h
        obtain ⟨pa,da,_⟩ := Nat.mem_primeFactors.mp h
        by_cases early : a ≤ j
        · exact Nat.mem_primeFactors.mpr ⟨pa,(Nat.dvd_add_iff_right (prior a pa (early.trans_lt jl) ap)).mpr da,jp.ne'⟩
        · exact (two_primes jp pr pa (Ne.symm ar) jl (by omega) next da sol).elim
      · intro h
        obtain ⟨pa,da,_⟩ := Nat.mem_primeFactors.mp h
        exact pa.mem_primeFactors (dvd_add (prior a pa ((Nat.le_of_dvd jp da).trans_lt jl) ap) da) (by omega)
    split <;> simp [ar,ap,other]

end Erdos889.SecondMissing
#print axioms Erdos889.SecondMissing.support
#print axioms Erdos889.SecondMissing.recursive_support
