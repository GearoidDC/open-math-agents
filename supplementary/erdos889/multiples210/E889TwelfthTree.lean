import E889GcdSupport
import E889FourteenPowers
import E889TreeShard
import E889PreparedTables

/-! A twelfth power at any small first hit can close an entire residue subtree. -/
namespace Erdos889.TwelfthTree
open Finset ResidueBranches

def power (q m : ℕ) := (q-1)/(q-1).gcd m

def ready (m D R d x y z w : ℕ) (rows : List (ℕ×ℕ)) : Bool :=
  rows.all fun i =>
    let t := power i.1 m
    decide (i.1∣D ∧ Nat.ModEq i.1 (R+d) i.2 ∧
      Nat.ModEq i.1 ((x^t)^m) 1 ∧ Nat.ModEq i.1 ((y^t)^m) 1 ∧
      Nat.ModEq i.1 ((z^t)^m) 1 ∧ Nat.ModEq i.1 ((w^t)^m) 1)

def test (m x y z w a b c e : ℕ) (rows : List (ℕ×ℕ)) : Bool :=
  rows.all fun i =>
    let t := power i.1 m
    decide (Nat.ModEq i.1 ((x^t)^a*(y^t)^b*(z^t)^c*(w^t)^e) (i.2^t))

theorem sound {m n D R d x y z w a b c e : ℕ} {rows : List (ℕ×ℕ)}
    (rdy : ready m D R d x y z w rows=true) (res : Nat.ModEq D n R)
    (fac : n+d=x^a*y^b*z^c*w^e) : test m x y z w (a%m) (b%m) (c%m) (e%m) rows=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨dv,tt,xx,yy,zz,ww⟩ := of_decide_eq_true (List.all_eq_true.mp rdy i hi)
  let t := power i.1 m
  have eq := (((res.of_dvd dv).add_right d).trans tt).pow t
  rw [fac,mul_pow,mul_pow,mul_pow,pow_right_comm x,pow_right_comm y,pow_right_comm z,pow_right_comm w] at eq
  apply decide_eq_true
  exact ((((NeighborSquare.periodic xx a).mul (NeighborSquare.periodic yy b)).mul
    (NeighborSquare.periodic zz c)).mul (NeighborSquare.periodic ww e)).trans eq

theorem merge_residue {e r : ℕ} (tiny : r<12) (a : e%3=r%3) (b : e%4=r%4) : e%12=r := by omega

theorem impossible {n D R d u : ℕ} (res : Nat.ModEq D n R) (contains : 31∣D)
    (miss : ¬31∣R) (big : 330<n) (sol : v_l 1 n=1) (pos : 0<d) (small : d≤30)
    (shape : n+d=d*u^12) : False := by
  obtain ⟨large,_,div,_⟩ := Multiples.further_solutions_40 big sol
  have prime : (n+1).Prime := by
    rcases PowerPairs.large_successor big sol with h|⟨p,pp,he⟩
    · exact h
    · have dn := (by decide : 31∣29682952539240).trans
        (SquareThirtySeven.square_multiple_of_29682952539240 big pp he sol)
      exact (miss (Nat.modEq_zero_iff_dvd.mp ((res.of_dvd contains).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn)))).elim
  have huge : 1<u := by
    by_contra! bad
    have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left bad 12)
    simp only [one_pow,mul_one] at h
    omega
  exact PrimeTwentyNine.no_twelfth_through_thirty pos small (by omega)
    ((by decide : 9699690∣6469693230).trans div) prime huge shape sol

end Erdos889.TwelfthTree
#print axioms Erdos889.TwelfthTree.sound
#print axioms Erdos889.TwelfthTree.impossible