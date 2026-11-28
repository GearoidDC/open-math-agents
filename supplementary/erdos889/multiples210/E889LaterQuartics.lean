import E889FourteenPowers

/-! Character reductions for the Sophie Germain factors at offsets 105 and 130. -/
namespace Erdos889.LaterQuartics
set_option maxHeartbeats 1500000

structure Row where
  k : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq

def rows : List Row := [⟨21,3,7⟩,⟨26,2,13⟩]

theorem quartic {r : Row} (mem : r∈rows) {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (hit : 31∣n+r.k) : ∃ z : ℕ, 0<z ∧ 31∣z ∧ n+r.k=r.k*z^4 := by
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have d := (by decide : 223092870∣6469693230).trans div
  have t : ∀ r ∈ rows, 0<r.k ∧ r.k<29 ∧ r.x*r.y∣223092870 ∧ r.x*r.y=r.k ∧
      (r.x*r.y).Coprime 31 ∧ (∀ p : Fin 29, p.val.Prime → p.val∣r.k → p.val=r.x ∨ p.val=r.y) ∧
      ∀ a b c : Fin 4, Fourteen.test 4 r.k r.x r.y 31 a b c = true →
        a.val=1 ∧ b.val=1 ∧ c.val=0 := by decide +kernel
  obtain ⟨kp,lt,dxy,fact,cp,base,tab⟩ := t r mem
  obtain ⟨a,b,c,eq,_,_,_⟩ := PrimeTwentyNine.supported_offset (x:=r.x) (y:=r.y)
    (by decide : Nat.Prime 31) (by omega) kp lt d hit (dvd_add (dxy.trans d) (fact ▸ dvd_refl _)) cp base sol
  obtain ⟨ra,rb,rc⟩ := tab ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩
    ⟨c%4,Nat.mod_lt _ (by decide)⟩ (Fourteen.sound div eq)
  dsimp only at ra rb rc
  let z := r.x^(a/4)*r.y^(b/4)*31^(c/4)
  have shape : n+r.k=r.k*z^4 := by
    rw [eq,Fourteen.group r.x a 4,Fourteen.group r.y b 4,Fourteen.group 31 c 4,ra,rb,rc,←fact]
    dsimp only [z]
    ring
  refine ⟨z,?_,?_,shape⟩
  · by_contra! zero
    rw [show z=0 by omega] at shape
    simp at shape
    omega
  · rw [shape] at hit
    have pr : Nat.Prime 31 := by decide
    exact pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hit).resolve_left (fun h =>
      (Nat.not_le_of_gt (lt.trans (by decide : 29<31))) (Nat.le_of_dvd kp h)))

theorem no109 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (pp : (n+1).Prime)
    (hit : 31∣n+26) (aux : 109∣n+21) : False := by
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have d := (by decide : 223092870∣6469693230).trans div
  obtain ⟨a,b,c,eq,_,_,_⟩ := PrimeTwentyNine.supported_offset (x:=3) (y:=7)
    (by decide : Nat.Prime 109) (by decide : 21<109) (by decide : 0<21) (by decide : 21<29)
    d aux (dvd_add ((by decide : 3*7∣223092870).trans d) (by decide)) (by decide) (by decide) sol
  have obs : Nat.ModEq 31 (n+21) 26 := by
    apply Nat.ModEq.add_right_cancel' 5
    exact Nat.modEq_zero_iff_dvd.mpr hit |>.trans (by decide)
  rw [eq] at obs
  have v := obs.pow 5
  rw [mul_pow,mul_pow,pow_right_comm 3,pow_right_comm 7,pow_right_comm 109] at v
  have v' := (((NeighborSquare.periodic (show Nat.ModEq 31 ((3^5)^12) 1 by decide) a).mul
    (NeighborSquare.periodic (show Nat.ModEq 31 ((7^5)^12) 1 by decide) b)).mul
    (NeighborSquare.periodic (show Nat.ModEq 31 ((109^5)^12) 1 by decide) c)).trans v
  have tab : ∀ a b c : Fin 12, Fourteen.test 12 21 3 7 109 a b c = true →
      Nat.ModEq 31 ((3^5)^a.val*(7^5)^b.val*(109^5)^c.val) (26^5) →
      a.val=1 ∧ b.val=1 ∧ c.val=0 := by decide +kernel
  obtain ⟨ra,rb,rc⟩ := tab ⟨a%12,Nat.mod_lt _ (by decide)⟩ ⟨b%12,Nat.mod_lt _ (by decide)⟩
    ⟨c%12,Nat.mod_lt _ (by decide)⟩ (Fourteen.sound div eq) v'
  dsimp only at ra rb rc
  let z := 3^(a/12)*7^(b/12)*109^(c/12)
  have shape : n+21=21*z^12 := by
    rw [eq,Fourteen.group 3 a 12,Fourteen.group 7 b 12,Fourteen.group 109 c 12,ra,rb,rc]
    dsimp only [z]
    ring
  have high := (Multiples.further_solutions_40 big sol).1
  have large : 1<z := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 12
    clear * - h shape high
    omega
  exact PrimeTwentyNine.no_twelfth_through_thirty (by decide) (by decide) (by clear * - high; omega)
    ((by decide : 9699690∣6469693230).trans div) pp large shape sol

end Erdos889.LaterQuartics
#print axioms Erdos889.LaterQuartics.quartic
#print axioms Erdos889.LaterQuartics.no109
