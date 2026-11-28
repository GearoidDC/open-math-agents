import E889NeighborSquareShape

/-! Factoring at a lower offset rules out three first hits of 31. -/
namespace Erdos889.NeighborSquare
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

theorem smooth {x y : ℕ} (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p=x ∨ p=y) : ∃ a b : ℕ, m=x^a*y^b := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,by simp⟩
  | prime_mul p u pp ih =>
    obtain ⟨a,b,h⟩ := ih (Nat.pos_of_mul_pos_left pos)
      (fun q pq d => sup q pq (dvd_mul_of_dvd_right d _))
    rcases sup p pp (dvd_mul_right p u) with rfl|rfl
    · exact ⟨a+1,b,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b+1,by rw [h,pow_succ]; ring⟩

private def testNeighbor (r : Row) (side : Bool) (a b : ℕ) : Bool :=
  [7,11,31].all fun q =>
    let z := r.x^a*r.y^b+(if side then 1 else q-1)
    if q=31 then decide (Nat.ModEq q z 0) else decide (Nat.ModEq q (r.d*z^2) r.k)

private theorem new_prime {r : Row} (mem : r∈rows) {n z F : ℕ} (fp : 0<F)
    (div : 6469693230∣n) (hit : 31∣z) (eq : n+r.k=r.d*z^2)
    (side : Bool) (adj : if side then F+1=z else z+1=F) :
    ∃ p, Nat.Prime p ∧ p∣F ∧ p≠r.x ∧ p≠r.y := by
  by_contra! none
  obtain ⟨a,b,h⟩ := smooth F fp (fun p pp dv => by
    by_cases e : p=r.x
    · exact Or.inl e
    · exact Or.inr (none p pp dv e))
  have tab : ∀ r∈rows, ∀ side : Bool, ∀ a b : Fin 30,
      testNeighbor r side a b = false := by decide +kernel
  have no := tab r mem side ⟨a%30,Nat.mod_lt _ (by decide)⟩ ⟨b%30,Nat.mod_lt _ (by decide)⟩
  have yes : testNeighbor r side (a%30) (b%30) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have data : ∀ r∈rows, ∀ q∈([7,11,31] : List ℕ), 0<q ∧
        (q=31 ∨ q∣6469693230) ∧ Nat.ModEq q (r.x^30) 1 ∧ Nat.ModEq q (r.y^30) 1 := by decide
    obtain ⟨qp,small,px,py⟩ := data r mem q hq
    have val := ((periodic px a).mul (periodic py b)).add_right (if side then 1 else q-1)
    rw [←h] at val
    have near : Nat.ModEq q (F+(if side then 1 else q-1)) z := by
      cases side
      · simp only [Bool.false_eq_true,if_false] at adj ⊢
        rw [←adj,show z+1+(q-1)=z+q by omega]
        exact Nat.add_mod_right z q
      · change F+1=z at adj
        change Nat.ModEq q (F+1) z
        rw [adj]
    have value := val.trans near
    by_cases last : q=31
    · rw [if_pos last,decide_eq_true_eq]
      exact value.trans (Nat.modEq_zero_iff_dvd.mpr (last ▸ hit))
    · simp only [last,if_false,decide_eq_true_eq]
      have actual := (Nat.modEq_zero_iff_dvd.mpr ((small.resolve_left last).trans div)).add_right r.k
      rw [zero_add,eq] at actual
      exact ((value.pow 2).mul_left r.d).trans actual
  rw [yes] at no
  contradiction

theorem exclude_row {n : ℕ} {r : Row} (mem : r∈rows) (big : 330<n) (sol : v_l 1 n=1)
    (hit : 31∣n+r.k) : False := by
  obtain ⟨z,zpos,dz,eq⟩ := shape mem big sol hit
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zpos.ne'
  have wpos : 0<w := by have := Nat.le_of_dvd zpos dz; omega
  obtain ⟨p,pp,dp,px,py⟩ := new_prime mem wpos div dz eq true (by rfl)
  obtain ⟨q,pq,dq,qx,qy⟩ := new_prime mem (F:=w+2) (by omega) div dz eq false (by rfl)
  let j := r.k-r.d
  have data : ∀ r∈rows, r.d<r.k ∧ 2<r.k-r.d ∧ r.k-r.d<30 ∧
      ∀ p : Fin 30, p.val.Prime → p.val≤r.k-r.d → p.val∣6469693230 ∧
      (p.val∣r.k-r.d → p.val=r.x ∨ p.val=r.y) := by decide
  obtain ⟨lt,low,hi,small⟩ := data r mem
  have shift : n+j=r.d*(w*(w+2)) := by
    have expand : r.d*(w+1)^2=r.d*(w*(w+2))+r.d := by ring
    rw [expand] at eq
    dsimp only [j]
    omega
  have large {s : ℕ} (sp : s.Prime) (d : s∣n+j) (sx : s≠r.x) (sy : s≠r.y) : j<s := by
    by_contra! bound
    obtain ⟨dd,fac⟩ := small ⟨s,lt_of_le_of_lt bound hi⟩ sp bound
    exact (fac ((Nat.dvd_add_iff_right (dd.trans div)).mpr d)).elim sx sy
  have dp' : p∣n+j := shift ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dp _) _
  have dq' : q∣n+j := shift ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dq _) _
  have lp := large pp dp' px py
  have lq := large pq dq' qx qy
  have ne : p≠q := by
    rintro rfl
    have two := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_iff_right dp).mpr dq)
    omega
  exact two_primes (lt_trans (by decide : 0<2) low) pp pq ne lp lq dp' dq' sol

theorem exclude {n k : ℕ} (hk : k∈([12,18,24] : List ℕ)) (big : 330<n)
    (sol : v_l 1 n=1) : ¬31∣n+k := by
  have t : ∀ k ∈ ([12,18,24] : List ℕ), ∃ r ∈ rows, r.k=k := by decide
  obtain ⟨r,mem,rfl⟩ := t k hk
  exact exclude_row mem big sol

end Erdos889.NeighborSquare
#print axioms Erdos889.NeighborSquare.exclude
