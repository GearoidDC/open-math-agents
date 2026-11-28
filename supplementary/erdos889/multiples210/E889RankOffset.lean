import E889RankReduction
import E889SecondMissing

/-! Apply an individual rank witness to a first offset without assuming
certificates for the other offsets of the same missing prime. -/
namespace Erdos889.RankOffset
open Finset RankSieve OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2
set_option exponentiation.threshold 700000

theorem support {n p k : ℕ} (sol : v_l 1 n=1) (prime : p.Prime)
    (kp : 0<k) (lt : k<p) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    (hit : p∣n+k) : (n+k).primeFactors ⊆ insert p k.primeFactors := by
  rw [SecondMissing.recursive_support sol prime kp lt hit]
  apply Finset.insert_subset_insert
  intro q hq
  obtain ⟨le,pq⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
  exact pq.mem_primeFactors ((Nat.dvd_add_iff_right (prior q pq (le.trans_lt lt))).mpr
    (mem_filter.mp hq).2) kp.ne'

theorem exponent_bound {n p k u bound : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (small : k≤690000) (base : 2^u≤p) (cut : 650917<u*(bound+1))
    (kp : 0<k) : (n+k).factorization p≤bound := by
  have nx := Nat.add_pos_right n kp
  have cap := (Multiples.further_solutions_40 big sol).2.1
  have ksmall : k<2^650917 := small.trans_lt ((by decide : 690000<2^20).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 20≤650917)))
  have sz : n+k < 2^(650917+1) := by
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add cap ksmall
  have exp : u*((n+k).factorization p) < 650917+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left base _).trans (Nat.le_of_dvd nx (Nat.ordProj_dvd ..))).trans_lt sz
  by_contra! larger
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ exp))
    (cut.trans_le (Nat.mul_le_mul_left _ larger))

theorem excludes {n p k u bound : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prime : p.Prime) (small : k≤690000) (base : 2^u≤p) (cut : 650917<u*(bound+1))
    (kp : 0<k) (lt : k<p) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    (cs : List Certificate) (ok : cs.all (valid p (insert p k.primeFactors))=true)
    (large : bound<forced cs) : ¬p∣n+k := by
  intro hit
  have sx := support sol prime kp lt prior hit
  have dv := forced_dvd cs kp lt (mem_insert_self ..) sx (Finset.subset_insert ..) prior ok
  have le := Nat.le_of_dvd (prime.factorization_pos_of_dvd (Nat.add_pos_right n kp).ne' hit) dv
  exact (Nat.not_lt_of_ge (exponent_bound big sol small base cut kp)) (large.trans_le le)

end Erdos889.RankOffset
#print axioms Erdos889.RankOffset.excludes
