import E889MultiplesForty
import E889MissingPrimeCap
import E889FamilyCounting
import E889SupportCodes

/-! A global finite search by the least missing prime and the offset of its
first multiple. Each family consists of products with prescribed support,
shifted back by the offset. -/

namespace Erdos889.CandidateFamilies
noncomputable section

set_option maxRecDepth 4096
set_option exponentiation.threshold 700000
open Finset
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

def family (p k : ℕ) : Finset ℕ :=
  (SupportCodes.products (insert p k.primeFactors) 650917).image (fun t => t-k)

def offsets (p : ℕ) := Ico 1 p

@[irreducible] def primes := (range 690001).filter (fun p : ℕ => 31 ≤ p ∧ p.Prime)

@[irreducible] def candidates : Finset ℕ := primes.biUnion (fun p => (offsets p).biUnion (family p))

/-- For a further solution, all prime factors of the first multiple of the
least missing prime divide the offset or are that missing prime. -/
theorem first_family {n : ℕ} (big : 330 < n) (sol : v_l 1 n = 1) :
    ∃ p ∈ primes, ∃ k ∈ offsets p, p ∣ n+k ∧
      (n+k).primeFactors ⊆ insert p k.primeFactors ∧ n ∈ family p k := by
  obtain ⟨_,cap,div,_⟩ := Multiples.further_solutions_40 big sol
  obtain ⟨p,pp,bound,miss,first⟩ := MissingPrimeCap.first_missing (by omega : 0<n) cap
  have p31 : 31 ≤ p := by
    by_contra! small
    have table : ∀ i : Fin 31, i.val.Prime → i.val ∣ 6469693230 := by decide +kernel
    exact miss ((table ⟨p,small⟩ pp).trans div)
  let k := p - n%p
  have modlt := Nat.mod_lt n pp.pos
  have nz : n%p ≠ 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have kp : 0 < k := by dsimp only [k]; omega
  have kl : k < p := by dsimp only [k]; omega
  have hit : p ∣ n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt kl,show n%p+k=p by dsimp only [k]; omega,Nat.mod_self]
  have sup : (n+k).primeFactors ⊆ insert p k.primeFactors := by
    intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have dq := Nat.dvd_of_mem_primeFactors hq
    by_cases eq : q=p
    · exact mem_insert.mpr (Or.inl eq)
    by_cases early : q ≤ k
    · have d := (Nat.dvd_add_iff_right (first q pq (early.trans_lt kl))).mpr dq
      exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨pq,d,kp.ne'⟩))
    · exact (two_primes kp pp pq (Ne.symm eq) kl (by omega) hit dq sol).elim
  have small : k < 2^650917 := calc
    k < 2^20 := (kl.trans_le bound).trans_le (by decide : 690000 ≤ 2^20)
    _ ≤ 2^650917 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 20 ≤ 650917)
  have size : n+k < 2^(650917+1) := by
    rw [pow_succ]
    calc n+k < 2^650917+2^650917 := Nat.add_lt_add cap small
         _ = _ := (Nat.mul_two _).symm
  have pm : p ∈ primes := by
    rw [primes, mem_filter]
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le bound),p31,pp⟩
  refine ⟨p,pm,k,mem_Ico.mpr ⟨kp,kl⟩,hit,sup,?_⟩
  exact mem_image.mpr ⟨n+k,SupportCodes.mem_products _ (Nat.add_pos_right _ kp) sup size,Nat.add_sub_cancel n k⟩

theorem necessary {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : n∈candidates := by
  rw [candidates]
  obtain ⟨p,pm,k,km,_,_,h⟩ := first_family big sol
  exact mem_biUnion.mpr ⟨p,pm,mem_biUnion.mpr ⟨k,km,h⟩⟩

private theorem family_card {p k s : ℕ} (h : k.primeFactors.card ≤ s) :
    (family p k).card ≤ 650918^(s+1) := by
  calc
    _ ≤ _ := card_image_le
    _ ≤ _ := SupportCodes.card_products_le _ _
    _ ≤ 650918^(s+1) := Nat.pow_le_pow_right (by decide)
      ((card_insert_le p k.primeFactors).trans (Nat.add_le_add_right h 1))

@[irreducible] def remaining := candidates.filter (fun n => 10^40<n ∧ n<2^650917 ∧
  6469693230∣n ∧ n%41 ∉ [21,25,26,27,28,33,34,37,40])

theorem fewer_than_ten_to_53 : remaining.card < 10^53 := by
  have pc : primes.card ≤ 690001 := by
    rw [primes]
    exact (card_filter_le ..).trans (by rw [card_range])
  have bound (p : ℕ) (hp : p ∈ primes) : p ≤ 690000 := by
    rw [primes, mem_filter, mem_range] at hp
    exact Nat.le_of_lt_succ hp.1
  have c := FamilyCounting.card_lt_ten_pow_fifty_three family (fun _ _ _ h => family_card h)
    primes bound pc
  rw [remaining]
  apply lt_of_le_of_lt (card_filter_le ..)
  rw [candidates]
  exact c

/-- Eliminating the filtered families is equivalent to ruling out all larger solutions. -/
theorem largest_iff : (∀ n : ℕ, 330<n → v_l 1 n ≠ 1) ↔ ∀ n ∈ remaining, v_l 1 n ≠ 1 := by
  constructor
  · intro h n hn
    rw [remaining, mem_filter] at hn
    have low := hn.2.1
    exact h n (lt_trans (by decide : 330 < 10^40) low)
  · intro h n big sol
    apply h n _ sol
    rw [remaining, mem_filter]
    exact ⟨necessary big sol, Multiples.further_solutions_40 big sol⟩

end
end Erdos889.CandidateFamilies

#print axioms Erdos889.CandidateFamilies.necessary
#print axioms Erdos889.CandidateFamilies.largest_iff
#print axioms Erdos889.CandidateFamilies.fewer_than_ten_to_53
