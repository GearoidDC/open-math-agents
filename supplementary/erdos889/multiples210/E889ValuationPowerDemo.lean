import E889ValuationPower

/-! An actual maximal common power at the prime 67. -/
namespace Erdos889.ValuationPower.P67K65
set_option maxHeartbeats 0
private def ws (b : ℕ) : Witness := if b=5 then ⟨1,[(11,24),(17,45),(19,20),(31,36),(37,40)]⟩ else if b=13 then ⟨1,[(7,20),(19,20),(31,36),(41,15),(61,15)]⟩ else if b=67 then ⟨1,[(11,36),(17,15),(19,40),(31,36),(41,48),(43,20),(53,15)]⟩ else default
theorem shape {n : ℕ} (sol : v_l 1 n=1) (res : Nat.ModEq 7858321551080267055879090 n 1055595432234662738849430) :
    ∃ z : ℕ, n+65=65*z^60 := by
  have sup := GcdSupport.explicit (q:=67) (d:=65) sol res (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) ({5,13,67} : Finset ℕ) (by decide +kernel) (by decide +kernel)
  exact of_residue res (by decide) ({5,13,67} : Finset ℕ) sup (by decide +kernel) ws (by decide +kernel)
end Erdos889.ValuationPower.P67K65
#print axioms Erdos889.ValuationPower.P67K65.shape
