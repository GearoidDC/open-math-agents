import E889UpperPeriodic

/-! A single bitwise comparison bounds every coefficient of a packed
period or weight vector at once. -/
namespace Erdos889.UpperPeriodic
open HighPanel

private theorem geometric (r n : ℕ) :
    packVec (r+1) n (fun _ => 1)*r+1 = (r+1)^n := by
  induction n with
  | zero => simp [packVec]
  | succ n ih =>
    rw [packVec,pow_succ',←ih]
    ring

def laneMask (w n cap : ℕ) := ((2^(w*n)-1)/(2^w-1))*cap

theorem laneMask_eq {w : ℕ} (wpos : 0<w) (n cap : ℕ) :
    laneMask w n cap = packVec (2^w) n (fun _ => cap) := by
  have power : 1 < 2^w := Nat.one_lt_two_pow wpos.ne'
  have pos : 0 < 2^w-1 := by omega
  have h := geometric (2^w-1) n
  rw [Nat.sub_add_cancel power.le] at h
  have eq : (2^w)^n-1 = packVec (2^w) n (fun _ => 1)*(2^w-1) := by omega
  unfold laneMask
  rw [pow_mul,eq,Nat.mul_div_cancel _ pos,←packVec_mul]
  simp

theorem digit_le_of_mask {w n cap word i : ℕ} (wpos : 0<w) (small : cap<2^w)
    (mask : word &&& laneMask w n cap = word) (hi : i<n) :
    digit w word i ≤ cap := by
  have same := congrArg (fun v => digit w v i) mask
  change digit w (word &&& laneMask w n cap) i = digit w word i at same
  have distrib : digit w (word &&& laneMask w n cap) i =
      digit w word i &&& digit w (laneMask w n cap) i := by
    unfold digit
    rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  rw [distrib,laneMask_eq wpos,unpackVec _ _ _ (fun _ _ => small) hi] at same
  exact same ▸ Nat.and_le_right

end Erdos889.UpperPeriodic
#print axioms Erdos889.UpperPeriodic.digit_le_of_mask
