import E889RankSieve

/-! Uniform bounds on how many large nuisance primes one offset can contain.
These justify grouping offsets before applying modular character tests. -/
namespace Erdos889.RankSieve
open Finset

private theorem count_large {k cut lo m : ℕ} (pos : 0<k) (upper : k<lo^m) (one : 1≤lo)
    (gap : ∀ r : ℕ, r.Prime → cut<r → lo≤r) :
    (k.primeFactors.filter (cut < ·)).card < m := by
  let s := k.primeFactors.filter (cut < ·)
  have dv := (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset (cut < ·) k.primeFactors)).trans
    (Nat.prod_primeFactors_dvd k)
  have h : lo^s.card ≤ k := calc
    _ = ∏ _b ∈ s, lo := by simp
    _ ≤ ∏ b ∈ s, b := Finset.prod_le_prod' (fun b hb =>
      gap b (Nat.prime_of_mem_primeFactors (mem_filter.mp hb).1) (mem_filter.mp hb).2)
    _ ≤ k := Nat.le_of_dvd pos dv
  by_contra! bad
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right one bad).trans h)) upper

theorem at_most_two_above_83 {k : ℕ} (pos : 0<k) (cap : k≤690000) :
    (k.primeFactors.filter (83 < ·)).card ≤ 2 := by
  apply Nat.le_of_lt_succ
  apply count_large (lo:=89) pos (cap.trans_lt (by decide)) (by decide)
  intro r prime gt
  by_contra! lt
  have table : ∀ j : Fin 89, j.val.Prime → ¬83<j.val := by decide +kernel
  exact table ⟨r,lt⟩ prime gt

theorem at_most_one_above_830 {k : ℕ} (pos : 0<k) (cap : k≤690000) :
    (k.primeFactors.filter (830 < ·)).card ≤ 1 := by
  apply Nat.le_of_lt_succ
  exact count_large (lo:=831) pos (cap.trans_lt (by decide)) (by decide) (fun _ _ h => h)

end Erdos889.RankSieve
#print axioms Erdos889.RankSieve.at_most_two_above_83
#print axioms Erdos889.RankSieve.at_most_one_above_830
