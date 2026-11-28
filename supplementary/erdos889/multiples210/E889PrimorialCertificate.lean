import E889MissingPrimeCap

/-! Check blocks of candidate primes by one gcd with a small factorial.
Sorted blocks have disjoint supports and their products divide the primorial. -/
namespace Erdos889.PrimorialCertificate
open Finset

/-- Decode a block of increasing integers from its base-256 gaps. -/
def readGaps : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m+1, prev, packed =>
    let next := prev + packed%256
    next :: readGaps m next (packed/256)

def Block (lo hi w : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ q ∈ s, lo<q ∧ q≤hi ∧ q.Prime) ∧ s.prod id = w

theorem join {lo mid hi a b : ℕ} (lm : lo≤mid) (mh : mid≤hi)
    (ha : Block lo mid a) (hb : Block mid hi b) : Block lo hi (a*b) := by
  obtain ⟨s,hs,ea⟩ := ha
  obtain ⟨t,ht,eb⟩ := hb
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun q hq hq' =>
    (Nat.not_lt_of_ge (hs q hq).2.1) (ht q hq').1
  refine ⟨s∪t,?_,by rw [Finset.prod_union dis,ea,eb]⟩
  intro q hq
  rcases Finset.mem_union.mp hq with h|h
  · obtain ⟨lt,le,pr⟩ := hs q h
    exact ⟨lt,le.trans mh,pr⟩
  · obtain ⟨lt,le,pr⟩ := ht q h
    exact ⟨lm.trans_lt lt,le,pr⟩

theorem small_factor_test {x t : ℕ} (hx : 1<x) (upper : x<(t+1)^2)
    (cp : Nat.Coprime x t.factorial) : x.Prime := by
  by_contra composite
  have h := Nat.minFac_sq_le_self (by omega : 0<x) composite
  have le : x.minFac≤t := by
    by_contra! gt
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left gt 2)) (h.trans_lt upper)
  have pr := Nat.minFac_prime (by omega : x≠1)
  exact pr.ne_one (Nat.eq_one_of_dvd_coprimes cp (Nat.minFac_dvd x) (Nat.dvd_factorial pr.pos le))

theorem of_list {lo hi : ℕ} (xs : List ℕ)
    (bounds : ∀ q ∈ xs, lo<q ∧ q≤hi) (sorted : xs.IsChain (· < ·))
    (prime : ∀ q ∈ xs, q.Prime) : Block lo hi xs.prod := by
  have nd := (List.isChain_iff_pairwise.mp sorted).imp (fun h => Nat.ne_of_lt h)
  exact ⟨xs.toFinset, fun q h => ⟨(bounds q (List.mem_toFinset.mp h)).1,
    (bounds q (List.mem_toFinset.mp h)).2,prime q (List.mem_toFinset.mp h)⟩,
    by simpa using List.prod_toFinset id nd⟩

theorem batch {lo hi t : ℕ} (xs : List ℕ) (positive : 1≤lo)
    (bounds : ∀ q ∈ xs, lo<q ∧ q≤hi) (sorted : xs.IsChain (· < ·))
    (upper : hi<(t+1)^2) (coprime : xs.prod.Coprime t.factorial) : Block lo hi xs.prod := by
  apply of_list xs bounds sorted
  intro q h
  have div : q∣xs.prod := List.dvd_prod h
  exact small_factor_test (positive.trans_lt (bounds q h).1) ((bounds q h).2.trans_lt upper)
    (Nat.Coprime.of_dvd_left div coprime)

theorem le_primorial {lo hi w : ℕ} (cert : Block lo hi w) : w≤primorial hi := by
  obtain ⟨s,mem,rfl⟩ := cert
  have sub : s ⊆ hi.primesLE := fun q h => Nat.mem_primesLE.mpr (mem q h).2
  apply Nat.le_of_dvd (primorial_pos _)
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ id sub

end Erdos889.PrimorialCertificate
#print axioms Erdos889.PrimorialCertificate.batch
