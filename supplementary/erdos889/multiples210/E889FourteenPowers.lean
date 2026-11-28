import E889NeighborSquare

/-! Character tests for the quartic at offset 14 and two twelfth-power companions. -/
namespace Erdos889.Fourteen
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private def moduli : List ℕ := [5,7,11,13,17,19,23,29]

def test (m k x y z a b c : ℕ) : Bool :=
  moduli.all fun q =>
    let t := (q-1)/Nat.gcd (q-1) m
    !(((x^t)^m)%q == 1%q && ((y^t)^m)%q == 1%q && ((z^t)^m)%q == 1%q) ||
      ((x^t)^a*(y^t)^b*(z^t)^c)%q == (k^t)%q

theorem sound {n m k x y z a b c : ℕ} (div : 6469693230∣n)
    (shape : n+k=x^a*y^b*z^c) : test m k x y z (a%m) (b%m) (c%m) = true := by
  apply List.all_eq_true.mpr
  intro q mem
  let t := (q-1)/Nat.gcd (q-1) m
  by_cases ok : Nat.ModEq q ((x^t)^m) 1 ∧ Nat.ModEq q ((y^t)^m) 1 ∧ Nat.ModEq q ((z^t)^m) 1
  · have small : ∀ q ∈ moduli, q∣6469693230 := by decide
    have eq := ((Nat.modEq_zero_iff_dvd.mpr ((small q mem).trans div)).add_right k).pow t
    rw [shape,zero_add,mul_pow,mul_pow,pow_right_comm x,pow_right_comm y,pow_right_comm z] at eq
    exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr
      ((((NeighborSquare.periodic ok.1 a).mul (NeighborSquare.periodic ok.2.1 b)).mul
        (NeighborSquare.periodic ok.2.2 c)).trans eq)))
  · apply Bool.or_eq_true_iff.mpr
    left
    simp [Nat.ModEq,t] at ok ⊢
    tauto

theorem group (x a m : ℕ) : x^a=x^(a%m)*(x^(a/m))^m := by
  rw [←pow_mul,←pow_add,Nat.mul_comm (a/m),Nat.mod_add_div]

theorem quartic {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (hit : 31∣n+14) :
    ∃ z : ℕ, 0<z ∧ 31∣z ∧ n+14=14*z^4 := by
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have d := (by decide : 223092870∣6469693230).trans div
  obtain ⟨a,b,c,eq,_,_,_⟩ := PrimeTwentyNine.supported_offset (x:=2) (y:=7)
    (by decide : Nat.Prime 31) (by decide : 14<31) (by decide : 0<14) (by decide : 14<29)
    d hit (dvd_add ((by decide : 2*7∣223092870).trans d) (by decide)) (by decide) (by decide) sol
  have tab : ∀ a b c : Fin 4, test 4 14 2 7 31 a b c = true →
      a.val=1 ∧ b.val=1 ∧ c.val=0 := by decide +kernel
  obtain ⟨ra,rb,rc⟩ := tab ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩
    ⟨c%4,Nat.mod_lt _ (by decide)⟩ (sound div eq)
  dsimp only at ra rb rc
  let z := 2^(a/4)*7^(b/4)*31^(c/4)
  have shape : n+14=14*z^4 := by
    rw [eq,group 2 a 4,group 7 b 4,group 31 c 4,ra,rb,rc]
    dsimp only [z]
    ring
  refine ⟨z,by dsimp [z]; positivity,?_,shape⟩
  rw [shape] at hit
  have pr : Nat.Prime 31 := by decide
  exact pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hit).resolve_left (by decide))

theorem no_twelfth {n j q : ℕ} (row : (j,q)∈([(29,41),(17,53)] : List (ℕ×ℕ)))
    (big : 330<n) (sol : v_l 1 n=1) (pp : (n+1).Prime) (hit : q∣n+j) : False := by
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have info : ∀ r∈([(29,41),(17,53)] : List (ℕ×ℕ)), 0<r.1 ∧ r.1≤29 ∧ r.1<r.2 ∧
      r.2.Prime ∧ ∀ p : Fin 30, p.val.Prime → p.val∣6469693230 ∧ (p.val∣r.1 → p.val=r.1) := by decide
  obtain ⟨jp,lo,jq,pq,old⟩ := info _ row
  obtain ⟨a,b,shape⟩ := NeighborSquare.smooth (x:=j) (y:=q) (n+j) (by omega) (by
    intro p hp dp
    by_cases e : p≤j
    · obtain ⟨dvd,eq⟩ := old ⟨p,by omega⟩ hp
      exact Or.inl (eq ((Nat.dvd_add_iff_right (dvd.trans div)).mpr dp))
    · by_cases h : p=q
      · exact Or.inr h
      · exact (two_primes jp hp pq h (by omega) jq dp hit sol).elim)
  have h : n+j=j^a*q^b*1^0 := by simpa only [pow_zero,mul_one] using shape
  have tab : ∀ r∈([(29,41),(17,53)] : List (ℕ×ℕ)), ∀ a b : Fin 12,
      test 12 r.1 r.1 r.2 1 a b 0 = true → a.val=1 ∧ b.val=0 := by decide +kernel
  obtain ⟨ra,rb⟩ := tab _ row ⟨a%12,Nat.mod_lt _ (by decide)⟩ ⟨b%12,Nat.mod_lt _ (by decide)⟩
    (sound div h)
  dsimp only at ra rb
  let z := j^(a/12)*q^(b/12)
  have eq : n+j=j*z^12 := by
    rw [shape,group j a 12,group q b 12,ra,rb]
    dsimp only [z]
    ring
  have high := (Multiples.further_solutions_40 big sol).1
  have zlarge : 1<z := by
    by_contra! small
    have := Nat.mul_le_mul_left j (Nat.pow_le_pow_left small 12)
    simp only [one_pow,mul_one] at this
    omega
  exact PrimeTwentyNine.no_twelfth_through_thirty jp (by omega) (by omega)
    ((by decide : 9699690∣6469693230).trans div) pp zlarge eq sol

end Erdos889.Fourteen
#print axioms Erdos889.Fourteen.quartic
#print axioms Erdos889.Fourteen.no_twelfth
