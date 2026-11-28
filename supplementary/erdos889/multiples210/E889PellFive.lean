import E889NeighborSquareShape

/-! A short descent for the negative Pell equation modulo 31. -/
namespace Erdos889.PellFive

private def orbit : List (ℕ×ℕ) := [(2,1),(7,17),(0,26),(24,17),(29,1)]

private theorem reduce {x y : ℕ} (eq : x^2+1=5*y^2) : (x%31,y%31)∈orbit := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases small : y<5
    · have xb : x<10 := by
        by_contra! large
        have lo := Nat.pow_le_pow_left large 2
        have hi := Nat.pow_le_pow_left (show y≤4 by omega) 2
        omega
      have tab : ∀ x : Fin 10, ∀ y : Fin 5, x.val^2+1=5*y.val^2 → (x.val%31,y.val%31)∈orbit := by decide
      exact tab ⟨x,xb⟩ ⟨y,small⟩ eq
    have ys := Nat.pow_le_pow_left (show 5≤y by omega) 2
    have lo : 20*y≤9*x := by
      by_contra! gt
      have sq := Nat.pow_le_pow_left gt.le 2
      nlinarith only [eq,ys,sq]
    have hi : 4*x≤9*y := by
      by_contra! gt
      have sq := Nat.pow_le_pow_left gt.le 2
      nlinarith only [eq,ys,sq]
    have smaller : 9*y-4*x<y := by
      have big : 2*y<x := by
        by_contra! le
        have sq := Nat.pow_le_pow_left le 2
        nlinarith only [eq,ys,sq]
      omega
    let X := 9*x-20*y
    let Y := 9*y-4*x
    have equal : X^2+1=5*Y^2 := by
      dsimp only [X,Y]
      zify [lo,hi] at eq ⊢
      nlinarith only [eq]
    have prior := ih Y smaller equal
    have ex : X+20*y=9*x := Nat.sub_add_cancel lo
    have ey : Y+4*x=9*y := Nat.sub_add_cancel hi
    have rx : x=9*X+20*Y := by omega
    have ry : y=4*X+9*Y := by omega
    have tab : ∀ b ∈ orbit, ((9*b.1+20*b.2)%31,(4*b.1+9*b.2)%31)∈orbit := by decide
    have xx := ((Nat.mod_modEq X 31).mul_left 9).add ((Nat.mod_modEq Y 31).mul_left 20)
    have yy := ((Nat.mod_modEq X 31).mul_left 4).add ((Nat.mod_modEq Y 31).mul_left 9)
    rw [←rx] at xx
    rw [←ry] at yy
    rw [←xx,←yy]
    exact tab _ prior

theorem excludes_neighbors {x y : ℕ} (equation : x^2+1=5*y^2) :
    x%31≠1 ∧ x%31≠30 := by
  have tab : ∀ b∈orbit, b.1≠1 ∧ b.1≠30 := by decide
  exact tab _ (reduce equation)

end Erdos889.PellFive
#print axioms Erdos889.PellFive.excludes_neighbors
