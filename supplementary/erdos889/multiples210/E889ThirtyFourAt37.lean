import E889NeighborSquareShape

/-! The quadratic characters at 5 and 37 disagree on smoothness of the
first cyclotomic factor at offset 68. -/
namespace Erdos889.ThirtyFourAt37
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private theorem smooth (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p=2 ∨ p=17 ∨ p=41) :
    ∃ a b c : ℕ, m=2^a*17^b*41^c := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,0,by decide⟩
  | prime_mul p s pp ih =>
    obtain ⟨a,b,c,h⟩ := ih (Nat.pos_of_mul_pos_left pos)
      (fun q pq dv => sup q pq (dvd_mul_of_dvd_right dv _))
    rcases sup p pp (dvd_mul_right p s) with rfl|rfl|rfl
    · exact ⟨a+1,b,c,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b+1,c,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b,c+1,by rw [h,pow_succ]; ring⟩

private theorem first_prime {A : ℕ} (pos : 0<A) (five : Nat.ModEq 5 A 2)
    (thirtyseven : Nat.ModEq 37 A 1) : ∃ p, Nat.Prime p ∧ p∣A ∧ p≠2 ∧ p≠17 ∧ p≠41 := by
  by_contra! none
  obtain ⟨a,b,c,eq⟩ := smooth A pos (fun p pp dv => by
    by_cases e : p=2
    · exact Or.inl e
    by_cases f : p=17
    · exact Or.inr (Or.inl f)
    exact Or.inr (Or.inr (none p pp dv e f)))
  have calcChar (q t v : ℕ) (h : Nat.ModEq q A v)
      (u : Nat.ModEq q ((2^t)^2) 1) (s : Nat.ModEq q ((17^t)^2) 1)
      (w : Nat.ModEq q ((41^t)^2) 1) :
      Nat.ModEq q ((2^t)^(a%2)*(17^t)^(b%2)*(41^t)^(c%2)) (v^t) := by
    have g := h.pow t
    rw [eq,mul_pow,mul_pow,pow_right_comm 2,pow_right_comm 17,pow_right_comm 41] at g
    exact (((NeighborSquare.periodic u a).mul (NeighborSquare.periodic s b)).mul
      (NeighborSquare.periodic w c)).trans g
  have tab : ∀ i j k : Fin 2,
      Nat.ModEq 5 ((2^2)^i.val*(17^2)^j.val*(41^2)^k.val) (2^2) →
      ¬Nat.ModEq 37 ((2^18)^i.val*(17^18)^j.val*(41^18)^k.val) (1^18) := by decide
  exact tab ⟨a%2,Nat.mod_lt _ (by decide)⟩ ⟨b%2,Nat.mod_lt _ (by decide)⟩
    ⟨c%2,Nat.mod_lt _ (by decide)⟩ (calcChar 5 2 2 five (by decide) (by decide) (by decide))
    (calcChar 37 18 1 thirtyseven (by decide) (by decide) (by decide))

theorem obstruct {n z : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (hit : 37∣n+34) (shape : n+34=34*z^12) : False := by
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have pr : Nat.Prime 37 := by decide
  rw [shape] at hit
  have dz := pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hit).resolve_left (by decide : ¬37∣34))
  have zpos : 1<z := by
    by_contra! le
    have bound := Nat.pow_le_pow_left le 12
    clear * - big shape bound
    omega
  let t := z^4
  let w := t-1
  let A := t+1
  let B := w^2+w+1
  have high : 16≤t := Nat.pow_le_pow_left zpos 4
  have tw : t=w+1 := by dsimp only [w]; omega
  have prod : A*B=z^12+1 := by
    rw [show z^12=t^3 by dsimp only [t]; rw [←pow_mul]]
    dsimp only [A,B]
    rw [tw]
    ring
  have shifted : n+68=34*(A*B) := by rw [prod,Nat.mul_add,mul_one,←shape]
  have thirty : Nat.ModEq 37 A 1 := by
    simpa only [A,t,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr dz).pow 4).add_right 1
  have five : Nat.ModEq 5 A 2 := by
    have deg := (Nat.modEq_zero_iff_dvd.mpr ((by decide : 5∣6469693230).trans div)).add_right 34
    rw [zero_add,shape] at deg
    have val := (((Nat.mod_modEq z 5).pow 12).mul_left 34).trans deg
    have tab : ∀ i : Fin 5, (34*i.val^12)%5=34%5 → Nat.ModEq 5 (i.val^4+1) 2 := by decide
    exact (((Nat.mod_modEq z 5).pow 4).add_right 1).symm.trans (tab ⟨_,Nat.mod_lt _ (by decide)⟩ val)
  obtain ⟨p,pp,dp,p2,p17,p41⟩ := first_prime (by dsimp only [A]; omega) five thirty
  have largep : 68<p := by
    by_contra! small
    have tab : ∀ s : Fin 69, s.val.Prime → s.val≠2 → s.val≠17 → s.val≠41 →
        ∀ i : Fin s.val, (i.val^4+1)%s.val≠0 := by decide +kernel
    exact tab ⟨p,by omega⟩ pp p2 p17 p41 ⟨_,Nat.mod_lt _ pp.pos⟩
      ((((Nat.mod_modEq z p).pow 4).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dp))
  have bp : 1<B := by dsimp only [B]; omega
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (show B≠1 by omega)
  have largeq : 68<q := by
    by_contra! small
    have tab : ∀ s : Fin 69, s.val.Prime → ∀ i : Fin s.val, ¬Nat.ModEq s.val (i.val^4) (i.val^8+1) := by decide +kernel
    have rel : B+t=z^8+1 := by
      rw [show z^8=t^2 by dsimp only [t]; rw [←pow_mul]]
      dsimp only [B]
      rw [tw]
      ring
    have val := (Nat.modEq_zero_iff_dvd.mpr dq).add_right t
    rw [rel,zero_add] at val
    have m := Nat.mod_modEq z q
    exact tab ⟨q,by omega⟩ pq ⟨_,Nat.mod_lt _ pq.pos⟩
      ((m.pow 4).trans (val.symm.trans ((m.pow 8).add_right 1).symm))
  have ne : p≠q := by
    rintro rfl
    have rel : B+3*A=A^2+3 := by dsimp only [B,A]; rw [tw]; ring
    have d := dvd_add dq (dvd_mul_of_dvd_right dp 3)
    rw [rel] at d
    have le := Nat.le_of_dvd (by decide : 0<3) ((Nat.dvd_add_iff_right (dp.trans (dvd_pow_self _ (by decide : 2≠0)))).mpr d)
    omega
  exact two_primes (by decide : 0<68) pp pq ne largep largeq
    (shifted ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dp B) 34)
    (shifted ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dq A) 34) sol

end Erdos889.ThirtyFourAt37
#print axioms Erdos889.ThirtyFourAt37.obstruct
