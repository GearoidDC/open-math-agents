import E889SmallOffsets

/-! Sophie Germain's identity at a neighboring offset of a fourth-power candidate. -/

namespace Erdos889.SophieFactors
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private theorem supported_two (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p=2 ∨ p=5) : ∃ a b : ℕ, m=2^a*5^b := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,by decide⟩
  | prime_mul p t pp ih =>
    obtain ⟨a,b,e⟩ := ih (Nat.pos_of_mul_pos_left pos) (fun q hq d => sup q hq (dvd_mul_of_dvd_right d _))
    rcases sup p pp (dvd_mul_right p t) with rfl|rfl
    · exact ⟨a+1,b,by rw [e,pow_succ]; ring⟩
    · exact ⟨a,b+1,by rw [e,pow_succ]; ring⟩

private theorem cyclic {x m q : ℕ} (h : Nat.ModEq q (x^m) 1) (a : ℕ) :
    Nat.ModEq q (x^(a%m)) (x^a) := by
  have z := ((h.pow (a/m)).mul_left (x^(a%m))).symm
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using z

private theorem obstruction {F : ℕ} (pos : 0<F) (mod4 : F%4≠0)
    (mod11 : F%11=1 ∨ F%11=5) (mod31 : F%31=2) :
    ∃ q : ℕ, q.Prime ∧ q∣F ∧ q≠2 ∧ q≠5 := by
  by_contra! none
  have sup (p : ℕ) (pp : p.Prime) (dp : p∣F) : p=2 ∨ p=5 := by
    by_cases h : p=2
    · exact Or.inl h
    · exact Or.inr (none p pp dp h)
  obtain ⟨a,b,e⟩ := supported_two F pos sup
  have ha : a < 2 := by
    by_contra! large
    exact mod4 (Nat.mod_eq_zero_of_dvd (e ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 large) _))
  let i : Fin 2 := ⟨a,ha⟩
  let j : Fin 15 := ⟨b%15,Nat.mod_lt _ (by decide)⟩
  have r11 := (cyclic (show Nat.ModEq 11 (5^15) 1 by decide) b).mul_left (2^a)
  have r31 := (cyclic (show Nat.ModEq 31 (5^15) 1 by decide) b).mul_left (2^a)
  rw [←e] at r11 r31
  have tab : ∀ i : Fin 2, ∀ j : Fin 15, (2^i.val*5^j.val)%31=2 →
      (2^i.val*5^j.val)%11≠1 ∧ (2^i.val*5^j.val)%11≠5 := by decide
  obtain ⟨h1,h5⟩ := tab i j (r31.trans (show F ≡ 2 [MOD 31] from mod31))
  rcases mod11 with v|v
  · exact h1 (r11.trans (show F ≡ 1 [MOD 11] from v))
  · exact h5 (r11.trans (show F ≡ 5 [MOD 11] from v))

set_option maxHeartbeats 2500000 in
/-- First offsets six and seven for 31 cannot give a fourth power after removing the offset. -/
theorem no_fourth {n k z : ℕ} (hk : k=6 ∨ k=7) (pos : 0<z)
    (div : 6469693230∣n) (hit : 31∣z) (shape : n+k=k*z^4) (sol : v_l 1 n=1) : False := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let A := w^2+1
  let B := (w+2)^2+1
  have prod : A*B=(w+1)^4+4 := by dsimp only [A,B]; ring
  have shift : n+5*k=k*(A*B) := by rw [prod,Nat.mul_add,←shape]; omega
  have conj (q : ℕ) : Nat.ModEq q ((w%q+1)^4) ((w+1)^4) :=
    ((Nat.mod_modEq w q).add_right 1).pow 4
  have evalA (q : ℕ) : Nat.ModEq q ((w%q)^2+1) A := ((Nat.mod_modEq w q).pow 2).add_right 1
  have evalB (q : ℕ) : Nat.ModEq q ((w%q+2)^2+1) B := (((Nat.mod_modEq w q).add_right 2).pow 2).add_right 1
  have four : A%4≠0 ∧ B%4≠0 := by
    have tab : ∀ i : Fin 4, (i.val^2+1)%4≠0 ∧ ((i.val+2)^2+1)%4≠0 := by decide
    rw [← evalA 4,← evalB 4]
    exact tab ⟨_,Nat.mod_lt _ (by decide)⟩
  have thirty : A%31=2 ∧ B%31=2 := by
    have tab : ∀ i : Fin 31, (i.val+1)%31=0 → (i.val^2+1)%31=2 ∧ ((i.val+2)^2+1)%31=2 := by decide
    rw [← evalA 31,← evalB 31]
    exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ (((Nat.mod_modEq w 31).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hit))
  have eleven : (A%11=1 ∨ A%11=5) ∧ (B%11=1 ∨ B%11=5) := by
    have dn := (by decide : 11∣6469693230).trans div
    have rr := (Nat.modEq_zero_iff_dvd.mpr dn).add_right k
    rw [zero_add,shape] at rr
    have reduced := ((conj 11).mul_left k).trans rr
    have tab : ∀ k ∈ ([6,7] : List ℕ), ∀ i : Fin 11, (k*(i.val+1)^4)%11=k%11 →
       ((i.val^2+1)%11=1 ∨ (i.val^2+1)%11=5) ∧ (((i.val+2)^2+1)%11=1 ∨ ((i.val+2)^2+1)%11=5) := by decide
    rw [← evalA 11,← evalB 11]
    exact tab k (by simpa using hk) ⟨_,Nat.mod_lt _ (by decide)⟩ reduced
  obtain ⟨p,pp,dp,p2,p5⟩ := obstruction (by dsimp [A]; omega) four.1 eleven.1 thirty.1
  obtain ⟨q,pq,dq,q2,q5⟩ := obstruction (by dsimp [B]; omega) four.2 eleven.2 thirty.2
  have large {s : ℕ} (ps : s.Prime) (ds : s∣A*B) (s2 : s≠2) (s5 : s≠5) : 5*k<s := by
    by_contra! low
    have d : s∣n+5*k := shift ▸ dvd_mul_of_dvd_right ds k
    have test : ∀ k ∈ ([6,7] : List ℕ), ∀ s : Fin 36, s.val.Prime → s.val≤5*k →
       (s.val≤29 → s.val∣5*k) → ∀ t : Fin s.val, (t.val^4+4)%s.val=0 → s.val=2 ∨ s.val=5 := by decide +kernel
    have prec : s≤29 → s∣5*k := by
      intro hs
      have t : ∀ i : Fin 30, i.val.Prime → i.val∣6469693230 := by decide
      exact (Nat.dvd_add_iff_right ((t ⟨s,Nat.lt_succ_of_le hs⟩ ps).trans div)).mpr d
    rw [prod] at ds
    have val := (((Nat.mod_modEq (w+1) s).pow 4).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr ds)
    exact (test k (by simpa using hk) ⟨s,by clear * - hk low; omega⟩ ps low prec ⟨_,Nat.mod_lt _ ps.pos⟩ val).elim s2 s5
  have pa : p∣A*B := dvd_mul_of_dvd_left dp _
  have qb : q∣A*B := dvd_mul_of_dvd_right dq _
  have distinct : p≠q := by
    rintro rfl
    have rel : B=A+4*(w+1) := by dsimp only [A,B]; ring
    rw [rel] at dq
    have dd := (Nat.dvd_add_iff_right dp).mpr dq
    rcases pp.dvd_mul.mp dd with d|d
    · have := Nat.le_of_dvd (by decide : 0<4) d
      have := large pp pa p2 p5
      omega
    · rw [prod] at pa
      have d4 := (Nat.dvd_add_iff_right (dvd_pow d (by decide : 4≠0))).mpr pa
      have := Nat.le_of_dvd (by decide : 0<4) d4
      have := large pp (dvd_mul_of_dvd_left dp B) p2 p5
      omega
  exact two_primes (by clear * - hk; omega) pp pq distinct (large pp pa p2 p5) (large pq qb q2 q5)
    (shift ▸ dvd_mul_of_dvd_right pa k) (shift ▸ dvd_mul_of_dvd_right qb k) sol

/-- Only ten of the thirty first offsets of 31 can occur at a further solution. -/
theorem remaining_thirty_one {n k : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (kp : 0<k) (bound : k<31) (hit : 31∣n+k) :
    k ∈ [11,12,14,18,21,22,24,26,28,30] := by
  have t : ∀ i : Fin 31, 0 < i.val → i.val ∈ [1,2,3,4,5,8,9,10,13,15,16,17,19,20,23,25,27,29] ∨
      (i.val=6 ∨ i.val=7) ∨ i.val ∈ [11,12,14,18,21,22,24,26,28,30] := by decide
  rcases t ⟨k,bound⟩ kp with early|extra|keep
  · exact (SmallOffsets.exclude_thirty_one big sol early hit).elim
  · obtain ⟨z,pos,dz,shape⟩ := SmallOffsets.quartic_shape extra big sol hit
    exact (no_fourth extra pos (Multiples.further_solutions_40 big sol).2.2.1 dz shape sol).elim
  · exact keep

end Erdos889.SophieFactors
#print axioms Erdos889.SophieFactors.no_fourth
#print axioms Erdos889.SophieFactors.remaining_thirty_one

