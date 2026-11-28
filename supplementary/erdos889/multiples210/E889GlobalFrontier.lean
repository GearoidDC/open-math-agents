import E889NeighborSquare
import E889SharperMissingPrime
import E889Prime31Seven
import E889Proof31K24
import E889Composite317
import E889MidRank433
import E889Prime503Closure
import E889OffsetCount

/-! Joint restrictions on the least missing prime and its first multiple. -/
namespace Erdos889.GlobalFrontier
open Finset

theorem excludes24 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : ¬31∣n+24 := by
  intro hit
  have left : Nat.ModEq 6469693230 n 12939386460 :=
    (Nat.modEq_zero_iff_dvd.mpr (Multiples.all_primes_through_29 big sol)).trans
      (Nat.modEq_zero_iff_dvd.mpr (by decide : 6469693230∣12939386460)).symm
  have right : Nat.ModEq 31 n 12939386460 := Nat.ModEq.add_right_cancel' 24
    ((Nat.modEq_zero_iff_dvd.mpr hit).trans (Nat.modEq_zero_iff_dvd.mpr (by decide : 31∣12939386460+24)).symm)
  exact TreeVerifier.K24.closed big sol
    ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 6469693230 31)).mp ⟨left,right⟩)

theorem form {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) :
    ∃ p k : ℕ, p.Prime ∧ 31≤p ∧ p≤451793 ∧ p≠317 ∧ p≠433 ∧ p≠503 ∧ ¬p∣n ∧
      (∀ q : ℕ, q.Prime → q<p → q∣n) ∧ 0<k ∧ k<p ∧ p∣n+k ∧
      (n+k).primeFactors = insert p k.primeFactors ∧ k.primeFactors.card≤6 ∧
      (p=31 → k∈([14,21,26,30] : List ℕ)) := by
  obtain ⟨_,cap,div,_⟩ := Multiples.further_solutions_40 big sol
  obtain ⟨p,pp,bound,miss,first⟩ := PrimorialCertificate.first_missing (by omega : 0<n) cap
  have lower : 31≤p := by
    by_contra! small
    have tab : ∀ i : Fin 31, i.val.Prime → i.val∣6469693230 := by decide +kernel
    exact miss ((tab ⟨p,small⟩ pp).trans div)
  have neq317 : p≠317 := by rintro rfl; exact miss (CompositeRank.P317.force big sol first)
  have neq433 : p≠433 := by rintro rfl; exact miss (MidRank.P433.force big sol first)
  have neq503 : p≠503 := by rintro rfl; exact miss (Rank503.force big sol first)
  let k := p-n%p
  have rm := Nat.mod_lt n pp.pos
  have nz : n%p≠0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have pos : 0<k := by dsimp only [k]; omega
  have lt : k<p := by dsimp only [k]; omega
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,show n%p+k=p by dsimp only [k]; omega,Nat.mod_self]
  have supp : (n+k).primeFactors=insert p k.primeFactors := by
    rw [SecondMissing.recursive_support sol pp pos lt hit]
    congr 1
    ext a
    simp only [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨le,pa⟩,da⟩
      exact ⟨pa,(Nat.dvd_add_iff_right (first a pa (le.trans_lt lt))).mpr da,pos.ne'⟩
    · rintro ⟨pa,da,_⟩
      have le := Nat.le_of_dvd pos da
      exact ⟨⟨le,pa⟩,dvd_add (first a pa (le.trans_lt lt)) da⟩
  have six : k.primeFactors.card≤6 := by
    by_contra! bad
    have h := OffsetCount.seven_exceptions (by omega : k≤690000) bad
    omega
  refine ⟨p,k,pp,lower,bound,neq317,neq433,neq503,miss,first,pos,lt,hit,supp,six,?_⟩
  intro ep
  subst p
  have h := Prime31Offsets.remaining big sol pos lt hit
  have gone : k ∉ ([12,18,24] : List ℕ) := fun membership => NeighborSquare.exclude membership big sol hit
  clear * - h gone
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h gone ⊢
  tauto

end Erdos889.GlobalFrontier
#print axioms Erdos889.GlobalFrontier.form
