import E889MultiplesForty

/-! Small prime divisors at offset one, and cubic and quartic characters at
the first multiple of 31. -/

namespace Erdos889.SmallOffsets
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

/-- A prime divisor of a further solution's successor must exceed 10²⁰. -/
theorem successor_divisor_large {n p : ℕ} (big : 330 < n) (sol : v_l 1 n = 1)
    (pp : p.Prime) (hit : p ∣ n + 1) : 10^20 < p := by
  have lower := (Multiples.further_solutions_40 big sol).1
  rcases PowerPairs.large_successor big sol with prime | ⟨q,pq,shape⟩
  · have e := (Nat.prime_dvd_prime_iff_eq pp prime).mp hit
    omega
  · rw [shape] at hit
    have e := (Nat.prime_dvd_prime_iff_eq pp pq).mp (pp.dvd_of_dvd_pow hit)
    by_contra! small
    have cap := Nat.pow_le_pow_left small 2
    rw [e, ← shape] at cap
    omega

private structure Row where
  k : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def rows : List Row := [
  ⟨2,2,1,1,0⟩, ⟨3,3,1,1,0⟩, ⟨4,2,1,2,0⟩, ⟨5,5,1,1,0⟩,
  ⟨8,2,1,3,0⟩, ⟨9,3,1,2,0⟩, ⟨10,2,5,1,1⟩, ⟨13,13,1,1,0⟩,
  ⟨15,3,5,1,1⟩, ⟨16,2,1,4,0⟩, ⟨17,17,1,1,0⟩, ⟨19,19,1,1,0⟩,
  ⟨20,2,5,2,1⟩, ⟨23,23,1,1,0⟩, ⟨25,5,1,2,0⟩, ⟨27,3,1,3,0⟩, ⟨29,29,1,1,0⟩]

private def moduli : List ℕ := [5,7,13,17,19,29]

private def test (r : Row) (m a b c : ℕ) : Bool :=
  moduli.all fun q =>
    let t := (q-1)/m
    !((r.x^t)^m % q == 1%q && (r.y^t)^m % q == 1%q && (31^t)^m % q == 1%q) ||
      ((r.x^t)^a*(r.y^t)^b*(31^t)^c)%q == r.k^t%q

private theorem cycle {x m q : ℕ} (h : Nat.ModEq q (x^m) 1) (a : ℕ) :
    Nat.ModEq q (x^(a%m)) (x^a) := by
  have z := ((h.pow (a/m)).mul_left (x^(a%m))).symm
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using z

private theorem test_sound {r : Row} {n a b c m : ℕ} (div : 6469693230 ∣ n)
    (shape : n+r.k = r.x^a*r.y^b*31^c) : test r m (a%m) (b%m) (c%m) = true := by
  unfold test
  rw [List.all_eq_true]
  intro q mem
  let t := (q-1)/m
  by_cases ok : Nat.ModEq q ((r.x^t)^m) 1 ∧ Nat.ModEq q ((r.y^t)^m) 1 ∧ Nat.ModEq q ((31^t)^m) 1
  · have small : ∀ q ∈ moduli, q ∣ 6469693230 := by decide
    have con : Nat.ModEq q (n+r.k) r.k := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr ((small q mem).trans div)).add_right r.k
    have h := ((cycle ok.1 a).mul (cycle ok.2.1 b)).mul (cycle ok.2.2 c)
    have eq := con.pow t
    rw [shape,mul_pow,mul_pow] at eq
    have swap (x a : ℕ) : (x^a)^t=(x^t)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [swap,swap r.y,swap 31] at eq
    exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr (h.trans eq)))
  · apply Bool.or_eq_true_iff.mpr
    left
    simp [Nat.ModEq, t] at ok ⊢
    tauto

private theorem residue_table (m : ℕ) (hm : m=3 ∨ m=4) :
    ∀ r ∈ rows, ∀ a b c : Fin m, test r m a b c = true →
      a.val=r.u%m ∧ (r.y=1 ∨ b.val=r.v%m) ∧ c.val=0 := by
  rcases hm with rfl|rfl <;> decide +kernel

private theorem factor (w x y : ℕ) (pos : 0<w)
    (sup : ∀ q : ℕ, q.Prime → q∣w → q=x ∨ q=y ∨ q=31) :
    ∃ a b c : ℕ, w=x^a*y^b*31^c := by
  induction w using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,0,by simp⟩
  | prime_mul p s pp ih =>
    obtain ⟨a,b,c,shape⟩ := ih (Nat.pos_of_mul_pos_left pos)
      (fun q pq dq => sup q pq (dvd_mul_of_dvd_right dq _))
    rcases sup p pp (dvd_mul_right p s) with rfl|rfl|rfl
    · exact ⟨a+1,b,c,by rw [shape,pow_succ]; ring⟩
    · exact ⟨a,b+1,c,by rw [shape,pow_succ]; ring⟩
    · exact ⟨a,b,c+1,by rw [shape,pow_succ]; ring⟩

private theorem exclude_row {n : ℕ} {r : Row} (mem : r ∈ rows) (big : 330<n)
    (div : 6469693230∣n) (pp : (n+1).Prime) (sol : v_l 1 n=1) (hit : 31∣n+r.k) : False := by
  have data : ∀ z ∈ rows, 0<z.k ∧ z.k≤30 ∧ z.k=z.x^z.u*z.y^z.v ∧ z.u<12 ∧ z.v<12 ∧
      ∀ q : Fin 31, q.val.Prime → q.val∣z.k → q.val=z.x ∨ q.val=z.y := by decide +kernel
  obtain ⟨kp,kl,jval,hu,hv,fac⟩ := data r mem
  obtain ⟨a,b,c,shape⟩ := factor (n+r.k) r.x r.y (by omega) (by
    intro q pr dq
    by_cases small : q ≤ r.k
    · have qr : q<31 := by omega
      have prev : ∀ z : Fin 31, z.val.Prime → z.val∣6469693230 := by decide
      have val := fac ⟨q,qr⟩ pr ((Nat.dvd_add_iff_right ((prev ⟨q,qr⟩ pr).trans div)).mpr dq)
      rcases val with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases eq : q=31
      · exact Or.inr (Or.inr eq)
      · exact (two_primes kp pr (by decide : Nat.Prime 31) eq (by omega) (by omega) dq hit sol).elim)
  have useM (m : ℕ) (hm : m=3 ∨ m=4) (pos : 0 < m) : a%m=r.u%m ∧ (r.y=1 ∨ b%m=r.v%m) ∧ c%m=0 :=
    residue_table m hm r mem ⟨a%m,Nat.mod_lt a pos⟩ ⟨b%m,Nat.mod_lt b pos⟩
      ⟨c%m,Nat.mod_lt c pos⟩ (test_sound div shape)
  obtain ⟨a3,b3,c3⟩ := useM 3 (Or.inl rfl) (by decide)
  obtain ⟨a4,b4,c4⟩ := useM 4 (Or.inr rfl) (by decide)

  let z := r.x^(a/12)*r.y^(b/12)*31^(c/12)
  have group (x e : ℕ) : x^e=x^(e%12)*(x^(e/12))^12 := by
    rw [←pow_mul,←pow_add,show e%12+e/12*12=e by omega]
  have ra : a%12=r.u := by omega
  have rb : r.y^(b%12)=r.y^r.v := by
    by_cases hy : r.y=1
    · simp [hy]
    · obtain b3 := b3.resolve_left hy
      obtain b4 := b4.resolve_left hy
      rw [show b%12=r.v by omega]
  have rc : c%12=0 := by omega
  have eq : n+r.k=r.k*z^12 := by
    rw [shape,group r.x a,group r.y b,group 31 c,ra,rb,rc,jval]
    dsimp only [z]
    rw [mul_pow,mul_pow,pow_zero]
    ring
  have large := (Multiples.further_solutions_40 big sol).1
  have hi : 1<z := by
    by_contra! low
    have zz := Nat.pow_le_pow_left low 12
    have cap := Nat.mul_le_mul_left r.k zz
    omega
  exact PrimeTwentyNine.no_twelfth_through_thirty kp kl (by omega)
    ((by decide : 9699690∣6469693230).trans div) pp hi eq sol

/-- Eighteen of the thirty first offsets for 31 are impossible. -/
theorem exclude_thirty_one {n k : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (mem : k ∈ [1,2,3,4,5,8,9,10,13,15,16,17,19,20,23,25,27,29]) : ¬31∣n+k := by
  intro hit
  by_cases first : k=1
  · subst k
    have := successor_divisor_large big sol (by decide : Nat.Prime 31) hit
    omega
  have choices : ∀ i ∈ ([1,2,3,4,5,8,9,10,13,15,16,17,19,20,23,25,27,29] : List ℕ),
      i≠1 → ∃ r ∈ rows, r.k=i := by
    decide +kernel
  obtain ⟨r,hm,e⟩ := choices k mem first
  rw [←e] at hit
  rcases PowerPairs.large_successor big sol with pp|⟨q,pq,eq⟩
  · exact exclude_row hm big (Multiples.further_solutions_40 big sol).2.2.1 pp sol hit
  · have d := (by decide : 31∣29682952539240).trans
      (SquareThirtySeven.square_multiple_of_29682952539240 big pq eq sol)
    have val : ∀ r ∈ rows, ¬31∣r.k := by decide
    exact val r hm ((Nat.dvd_add_iff_right d).mpr hit)

set_option maxHeartbeats 1000000 in
/-- Cubic characters are insufficient for offsets six and seven, but quartic
characters still give a fourth power with a base divisible by 31. -/
theorem quartic_shape {n k : ℕ} (hk : k=6 ∨ k=7) (big : 330<n) (sol : v_l 1 n=1)
    (hit : 31∣n+k) : ∃ z : ℕ, 0<z ∧ 31∣z ∧ n+k=k*z^4 := by
  let r : Row := if k=6 then ⟨6,2,3,1,1⟩ else ⟨7,7,1,1,0⟩
  let cases : List Row := [⟨6,2,3,1,1⟩,⟨7,7,1,1,0⟩]
  have hm : r ∈ cases ∧ r.k=k := by rcases hk with rfl|rfl <;> decide
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have d := (by decide : 223092870∣6469693230).trans div
  have valid : ∀ z ∈ cases, 0<z.k ∧ z.k<29 ∧ z.x*z.y∣223092870 ∧ z.x*z.y∣z.k ∧
      (z.x*z.y).Coprime 31 ∧ z.k=z.x^z.u*z.y^z.v ∧ z.u<4 ∧ z.v<4 ∧
      ∀ p : Fin 29, p.val.Prime → p.val∣z.k → p.val=z.x ∨ p.val=z.y := by decide
  obtain ⟨kp,kl,base,dj,cop,fact,hu,hv,qs⟩ := valid r hm.1
  rw [←hm.2] at hit ⊢
  obtain ⟨a,b,c,shape,_,_,_⟩ := PrimeTwentyNine.supported_offset
    (by decide : Nat.Prime 31) (by omega) kp kl d hit (dvd_add (base.trans d) dj) cop qs sol
  have tab : ∀ r ∈ cases, ∀ a b c : Fin 4, test r 4 a b c = true →
      a.val=r.u ∧ (r.y=1 ∨ b.val=r.v) ∧ c.val=0 := by decide +kernel
  obtain ⟨ra,rb,rc⟩ := tab r hm.1 ⟨a%4,Nat.mod_lt _ (by decide)⟩
      ⟨b%4,Nat.mod_lt _ (by decide)⟩ ⟨c%4,Nat.mod_lt _ (by decide)⟩ (test_sound div shape)
  dsimp only at ra rb rc
  have group (x e : ℕ) : x^e=x^(e%4)*(x^(e/4))^4 := by
    rw [←pow_mul,←pow_add,show e%4+e/4*4=e by omega]
  let z := r.x^(a/4)*r.y^(b/4)*31^(c/4)
  have eq : n+r.k=r.k*z^4 := by
    have ry : r.y^(b%4)=r.y^r.v := by rcases rb with h|h <;> simp [h]
    rw [shape,group r.x a,group r.y b,group 31 c,ra,ry,rc,fact]
    dsimp only [z]
    rw [mul_pow,mul_pow,pow_zero]
    ring
  refine ⟨z,?_,?_,eq⟩
  · by_contra! zero
    rw [show z=0 by omega] at eq
    omega
  · rw [eq] at hit
    have pr : Nat.Prime 31 := by decide
    rcases pr.dvd_mul.mp hit with dk|dz
    · exact ((Nat.not_le_of_gt (kl.trans (by decide : 29 < 31))) (Nat.le_of_dvd kp dk)).elim
    · exact pr.dvd_of_dvd_pow dz

end Erdos889.SmallOffsets
#print axioms Erdos889.SmallOffsets.successor_divisor_large
#print axioms Erdos889.SmallOffsets.exclude_thirty_one
#print axioms Erdos889.SmallOffsets.quartic_shape


