import E889FourteenOldPrimes

/-! Exclude the first hit of 31 at offset 14 using the two factors at offset 70. -/
namespace Erdos889.Fourteen
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2
open ResidueBranches

private theorem factor_prime {f : ℕ} (pos : 0<f) (odd : f%4≠0)
    (eleven : f%11=1 ∨ f%11=5) (thirty : f%31=2) :
    ∃ p, Nat.Prime p ∧ p∣f ∧ p≠2 ∧ p≠5 := by
  by_contra! bad
  obtain ⟨a,b,eq⟩ := NeighborSquare.smooth (x:=2) (y:=5) f pos (fun p hp dv => by
    by_cases e : p=2
    · exact Or.inl e
    · exact Or.inr (bad p hp dv e))
  have low : a<2 := by
    by_contra! large
    exact odd (Nat.mod_eq_zero_of_dvd (eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 large) _))
  have val (q : ℕ) (per : Nat.ModEq q (5^15) 1) : Nat.ModEq q (2^a*5^(b%15)) f :=
    eq ▸ (NeighborSquare.periodic per b).mul_left (2^a)
  have tab : ∀ i : Fin 2, ∀ j : Fin 15, (2^i.val*5^j.val)%31=2 →
      (2^i.val*5^j.val)%11≠1 ∧ (2^i.val*5^j.val)%11≠5 := by decide
  obtain ⟨h1,h5⟩ := tab ⟨a,low⟩ ⟨b%15,Nat.mod_lt _ (by decide)⟩
    ((val 31 (by decide)).trans (show Nat.ModEq 31 f 2 from thirty))
  rcases eleven with h|h
  · exact h1 ((val 11 (by decide)).trans (show Nat.ModEq 11 f 1 from h))
  · exact h5 ((val 11 (by decide)).trans (show Nat.ModEq 11 f 5 from h))

theorem closed : EmptyClass 200560490130 174681717210 := by
  intro n big sol res
  have hit : 31∣n+14 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 31∣200560490130)).add_right 14).trans (by decide))
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  obtain ⟨z,zpos,dz,shape⟩ := quartic big sol hit
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zpos.ne'
  let A := w^2+1
  let B := (w+2)^2+1
  have prod : A*B=(w+1)^4+4 := by dsimp only [A,B]; ring
  have shift : n+70=14*(A*B) := by rw [prod,Nat.mul_add,←shape]
  have succ : (n+1).Prime := by
    rcases PowerPairs.large_successor big sol with pp|⟨q,pq,eq⟩
    · exact pp
    · have dd := (by decide : 31∣29682952539240).trans
        (SquareThirtySeven.square_multiple_of_29682952539240 big pq eq sol)
      exact (False.elim ((by decide : ¬31∣14) ((Nat.dvd_add_iff_right dd).mpr hit)))
  have evalA (q : ℕ) : Nat.ModEq q ((w%q)^2+1) A := ((Nat.mod_modEq w q).pow 2).add_right 1
  have evalB (q : ℕ) : Nat.ModEq q ((w%q+2)^2+1) B := (((Nat.mod_modEq w q).add_right 2).pow 2).add_right 1
  have four : A%4≠0 ∧ B%4≠0 := by
    have t : ∀ i : Fin 4, (i.val^2+1)%4≠0 ∧ ((i.val+2)^2+1)%4≠0 := by decide
    rw [←evalA 4,←evalB 4]
    exact t ⟨_,Nat.mod_lt _ (by decide)⟩
  have thirty : A%31=2 ∧ B%31=2 := by
    have t : ∀ i : Fin 31, (i.val+1)%31=0 → (i.val^2+1)%31=2 ∧ ((i.val+2)^2+1)%31=2 := by decide
    rw [←evalA 31,←evalB 31]
    exact t ⟨_,Nat.mod_lt _ (by decide)⟩ (((Nat.mod_modEq w 31).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dz))
  have eleven : (A%11=1 ∨ A%11=5) ∧ (B%11=1 ∨ B%11=5) := by
    have rn := (Nat.modEq_zero_iff_dvd.mpr ((by decide : 11∣6469693230).trans div)).add_right 14
    rw [zero_add,shape] at rn
    have val := ((((Nat.mod_modEq w 11).add_right 1).pow 4).mul_left 14).trans rn
    have t : ∀ i : Fin 11, (14*(i.val+1)^4)%11=14%11 →
        ((i.val^2+1)%11=1 ∨ (i.val^2+1)%11=5) ∧ (((i.val+2)^2+1)%11=1 ∨ ((i.val+2)^2+1)%11=5) := by decide
    rw [←evalA 11,←evalB 11]
    exact t ⟨_,Nat.mod_lt _ (by decide)⟩ val
  obtain ⟨p,pp,dp,p2,p5⟩ := factor_prime (by dsimp only [A]; omega) four.1 eleven.1 thirty.1
  obtain ⟨q,pq,dq,q2,q5⟩ := factor_prime (by dsimp only [B]; omega) four.2 eleven.2 thirty.2
  have large {s : ℕ} (ps : s.Prime) (ds : s∣A*B) (s2 : s≠2) (s5 : s≠5) : 70<s := by
    by_contra! low
    have hit70 : s∣n+70 := shift ▸ dvd_mul_of_dvd_right ds 14
    have old : s≤29 → s∣70 := by
      intro le
      have all : ∀ b : Fin 30, b.val.Prime → b.val∣6469693230 := by decide
      exact (Nat.dvd_add_iff_right ((all ⟨s,by omega⟩ ps).trans div)).mpr hit70
    have t : ∀ s : Fin 71, s.val.Prime → s.val≠2 → s.val≠5 → (s.val≤29 → s.val∣70) →
        ∀ j : Fin s.val, (j.val^4+4)%s.val=0 → s.val∈([37,41,53,61] : List ℕ) := by decide +kernel
    rw [prod] at ds
    have val := (((Nat.mod_modEq (w+1) s).pow 4).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr ds)
    exact away res big sol succ (t ⟨s,by omega⟩ ps s2 s5 old ⟨_,Nat.mod_lt _ ps.pos⟩ val) hit70
  have pa : p∣A*B := dvd_mul_of_dvd_left dp _
  have qb : q∣A*B := dvd_mul_of_dvd_right dq _
  have lp := large pp pa p2 p5
  have lq := large pq qb q2 q5
  have ne : p≠q := by
    rintro rfl
    have rel : B=A+4*(w+1) := by dsimp only [A,B]; ring
    rw [rel] at dq
    rcases pp.dvd_mul.mp ((Nat.dvd_add_iff_right dp).mpr dq) with d|d
    · have := Nat.le_of_dvd (by decide : 0<4) d
      omega
    · rw [prod] at pa
      have d4 := (Nat.dvd_add_iff_right (dvd_pow d (by decide : 4≠0))).mpr pa
      have := Nat.le_of_dvd (by decide : 0<4) d4
      omega
  exact two_primes (by decide : 0<70) pp pq ne lp lq
    (shift ▸ dvd_mul_of_dvd_right pa 14) (shift ▸ dvd_mul_of_dvd_right qb 14) sol

end Erdos889.Fourteen
#print axioms Erdos889.Fourteen.closed
