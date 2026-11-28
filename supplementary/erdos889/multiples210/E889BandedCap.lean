import E889ProjectiveSieve
import E889MultiplesForty

/-! A common exponent bound for both bands of the high-prime search. -/
namespace Erdos889.ProjectiveSieve
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2
set_option exponentiation.threshold 700000

/-- Across the two bands a positive exponent divisible by the five
character orders is already too large, for every admissible offset. -/
theorem band_obstruction {n p k : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (pp : p.Prime) (lower : 6500<p) (upper : p≤690000) (off : k<p)
    (hit : p∣n+k) (divisors : ∀ ell ∈ ([5,7,11,13,17] : List ℕ),
      ell∣(n+k).factorization p) : False := by
  let e := (n+k).factorization p
  have combine {a b : ℕ} (cp : a.Coprime b) (ha : a∣e) (hb : b∣e) : a*b∣e :=
    cp.mul_dvd_of_dvd_of_dvd ha hb
  have h35 : 35∣e := combine (a:=5) (b:=7) (by decide) (divisors 5 (by decide)) (divisors 7 (by decide))
  have h385 : 385∣e := combine (a:=35) (b:=11) (by decide) h35 (divisors 11 (by decide))
  have h5005 : 5005∣e := combine (a:=385) (b:=13) (by decide) h385 (divisors 13 (by decide))
  have h85085 : 85085∣e := combine (a:=5005) (b:=17) (by decide) h5005 (divisors 17 (by decide))
  have pos : 0<n+k := by omega
  have he := Nat.le_of_dvd (pp.factorization_pos_of_dvd pos.ne' hit) h85085
  have hc := (Multiples.further_solutions_40 big sol).2.1
  have hk : k<2^650917 := (off.trans_le upper).trans_le ((by decide : 690000≤2^20).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 20≤650917)))
  have size : n+k<2^(650917+1) := by rw [pow_succ,Nat.mul_two]; exact Nat.add_lt_add hc hk
  have le : 2^(12*e) ≤ n+k := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by omega : 2^12≤p) _).trans
      (Nat.le_of_dvd pos (Nat.ordProj_dvd (n+k) p))
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt size)
  change 85085≤e at he
  omega

end Erdos889.ProjectiveSieve
#print axioms Erdos889.ProjectiveSieve.band_obstruction
