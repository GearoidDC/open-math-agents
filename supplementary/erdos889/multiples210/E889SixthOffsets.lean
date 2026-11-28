import E889SixthFactorPrimes

/-! Two further first offsets for the prime 31. -/
namespace Erdos889.SixthOffsets
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

set_option maxHeartbeats 2200000 in
/-- At offsets 11 and 22, the factorization of the neighboring sixth
power plus one rules out every solution above 330. -/
theorem exclude {n k : ℕ} (hk : k=11 ∨ k=22) (big : 330<n) (sol : v_l 1 n=1) : ¬31∣n+k := by
  intro hit
  obtain ⟨z,zpos,dz,shape⟩ := sixth_shape hk big sol hit
  obtain ⟨huge,_,div,_⟩ := Multiples.further_solutions_40 big sol
  have prime : (n+1).Prime := by
    rcases PowerPairs.large_successor big sol with h|⟨r,pr,he⟩
    · exact h
    · have dn := (by decide : 31∣29682952539240).trans
        (SquareThirtySeven.square_multiple_of_29682952539240 big pr he sol)
      have dk := (Nat.dvd_add_iff_right dn).mpr hit
      rcases hk with rfl|rfl <;> clear * - dk <;> omega
  have large := Nat.le_of_dvd zpos dz
  let w := z^2-1
  have wz : w+1=z^2 := by dsimp only [w]; have h := Nat.pow_pos zpos (n:=2); clear * - h; omega
  have wp : 0<w := by dsimp only [w]; have h := Nat.pow_le_pow_left large 2; clear * - h; omega
  let A := w+2
  let B := w^2+w+1
  have az : A=z^2+1 := by dsimp only [A]; clear * - wz; omega
  have prod : A*B=z^6+1 := calc
    _ = (w+1)^3+1 := by dsimp only [A,B]; ring
    _ = _ := by rw [wz,←pow_mul]
  have shift : n+2*k=k*(A*B) := by rw [prod,Nat.mul_add,mul_one,←shape]; omega
  have w31 : w ≡ 30 [MOD 31] := by
    have zr := (Nat.modEq_zero_iff_dvd.mpr dz).pow 2
    change z^2%31=0 at zr
    change w%31=30
    clear * - wz zr
    omega
  have m31 : A%31=1 := (w31.add_right 2).trans (show Nat.ModEq 31 (30+2) 1 by decide)
  have b31 : B%31=1 := (((w31.pow 2).add w31).add_right 1).trans
    (show Nat.ModEq 31 (30^2+30+1) 1 by decide)
  have m4 : A%4≠0 := by
    have v : ∀ t : Fin 4, (t.val^2+1)%4≠0 := by decide
    rw [az,←((Nat.mod_modEq z 4).pow 2).add_right 1]
    exact v ⟨_,Nat.mod_lt _ (by decide)⟩
  have m5 : A%5=2 := by
    have dn := (by decide : 5∣6469693230).trans div
    have h := (Nat.modEq_zero_iff_dvd.mpr dn).add_right k
    rw [zero_add,shape] at h
    have eq := (((Nat.mod_modEq z 5).pow 6).mul_left k).trans h
    have v : ∀ k ∈ ([11,22] : List ℕ), ∀ t : Fin 5,
        (k*t.val^6)%5=k%5 → (t.val^2+1)%5=2 := by decide
    rw [az,←((Nat.mod_modEq z 5).pow 2).add_right 1]
    exact v k (by simpa using hk) ⟨_,Nat.mod_lt _ (by decide)⟩ eq
  obtain ⟨p,pp,dp,np2,np37⟩ := left_prime (by dsimp only [A]; clear * - wz; omega) m4 m5 m31
  obtain ⟨q,qp,dq,nq2,nq37⟩ := right_prime wp b31
  have fresh {s : ℕ} (ps : s.Prime) (ds : s∣A*B) (ns2 : s≠2) (ns37 : s≠37) : 2*k<s := by
    by_contra! small
    have dn : s∣n+2*k := shift ▸ dvd_mul_of_dvd_right ds k
    have prior : s≤29 → s∣2*k := by
      intro hs
      have tab : ∀ i : Fin 30, i.val.Prime → i.val∣6469693230 := by decide
      exact (Nat.dvd_add_iff_right ((tab ⟨s,Nat.lt_succ_of_le hs⟩ ps).trans div)).mpr dn
    have n41 : s≠41 := by
      rintro rfl
      have ke : k=22 := by clear * - hk small; omega
      rw [ke] at dn
      exact PrimeTwentyNine.no_forty_one_up_to_nineteen (by clear * - huge; omega)
        ((by decide : 9699690∣6469693230).trans div) prime sol (k:=3) (by decide) (by decide) (by clear * - dn; omega)
    have table : ∀ k ∈ ([11,22] : List ℕ), ∀ s : Fin 45, s.val.Prime → s.val≤2*k →
        (s.val≤29 → s.val∣2*k) → s.val≠41 → ∀ t : Fin s.val,
        (t.val^6+1)%s.val=0 → s.val=2 ∨ s.val=37 := by decide +kernel
    rw [prod] at ds
    have reduced := (((Nat.mod_modEq z s).pow 6).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr ds)
    exact (table k (by simpa using hk) ⟨s,by clear * - hk small; omega⟩ ps small prior n41
      ⟨_,Nat.mod_lt _ ps.pos⟩ reduced).elim ns2 ns37
  have pa : p∣A*B := dvd_mul_of_dvd_left dp _
  have qb : q∣A*B := dvd_mul_of_dvd_right dq _
  have distinct : p≠q := by
    rintro rfl
    have identity : B+3*A=A^2+3 := by dsimp only [A,B]; ring
    have d3 := dvd_add dq (dvd_mul_of_dvd_right dp 3)
    rw [identity] at d3
    have sm := Nat.le_of_dvd (by decide : 0<3) ((Nat.dvd_add_iff_right (dvd_pow dp (by decide : 2≠0))).mpr d3)
    have := fresh pp pa np2 np37
    clear * - this hk sm
    omega
  exact two_primes (by clear * - hk; omega) pp qp distinct (fresh pp pa np2 np37) (fresh qp qb nq2 nq37)
    (shift ▸ dvd_mul_of_dvd_right pa k) (shift ▸ dvd_mul_of_dvd_right qb k) sol

/-- The eight remaining first offsets of a missing 31. -/
theorem remaining {n k : ℕ} (big : 330<n) (sol : v_l 1 n=1) (pos : 0<k) (lt : k<31) (hit : 31∣n+k) :
    k ∈ [12,14,18,21,24,26,28,30] := by
  have h := SophieFactors.remaining_thirty_one big sol pos lt hit
  have gone : ¬(k=11 ∨ k=22) := fun hk => exclude hk big sol hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  tauto

end Erdos889.SixthOffsets
#print axioms Erdos889.SixthOffsets.exclude
#print axioms Erdos889.SixthOffsets.remaining
