import E889CycloPanel

/-! Two checked smoothness panels certify an unbounded twelfth-power exclusion. -/
namespace Erdos889.CycloPanel
open CycloGeometry
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

theorem obstruct {D R d n z : ℕ} (res : Nat.ModEq D n R) (dp : 0<d) (large : 1<z)
    (sol : v_l 1 n=1) (shape : n+d=d*z^12) (left right : Panel)
    (leftOK : check D R d false left = true) (rightOK : check D R d true right = true) : False := by
  let w := z^4-1
  have high : 16≤z^4 := Nat.pow_le_pow_left large 4
  have hw : w+1=z^4 := by dsimp only [w]; omega
  let A := factor false w
  let B := factor true w
  have prod : A*B=z^12+1 := by
    rw [show z^12=(z^4)^3 by ring,←hw]
    change (w+2)*(w^2+w+1)=(w+1)^3+1
    ring
  have sh : n+2*d=d*(A*B) := by rw [prod,Nat.mul_add,mul_one,←shape]; omega
  obtain ⟨p,pp,pa,lp⟩ := prime_of_check res large shape hw false left
    (sh ▸ dvd_mul_of_dvd_right (dvd_mul_right A B) d) leftOK
  obtain ⟨q,pq,qb,lq⟩ := prime_of_check res large shape hw true right
    (sh ▸ dvd_mul_of_dvd_right (dvd_mul_left B A) d) rightOK
  have ne : p≠q := by
    rintro rfl
    have rel : B+3*A=A^2+3 := by dsimp [A,B,factor]; ring
    have div := dvd_add qb (dvd_mul_of_dvd_right pa 3)
    change p∣B+3*A at div
    rw [rel] at div
    have d3 := (Nat.dvd_add_iff_right (pa.trans (dvd_pow_self _ (by decide : 2≠0)))).mpr div
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)).mp d3
    subst p
    change 3∣w+2 at pa
    rw [show w+2=z^4+1 by omega] at pa
    have t : ∀ i : Fin 3, (i.val^4+1)%3≠0 := by decide
    exact t ⟨_,Nat.mod_lt _ (by decide)⟩
      ((((Nat.mod_modEq z 3).pow 4).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr pa))
  exact two_primes (by omega : 0<2*d) pp pq ne lp lq
    (sh ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pa B) d)
    (sh ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right qb A) d) sol

end Erdos889.CycloPanel
#print axioms Erdos889.CycloPanel.obstruct
