import E889UpperPeriodicPage
import E889UpperPeriodicBounds

/-! Each of the 77,824 digits in the first upper reference page is the
unreduced scalar dot product of the actual logarithm and weight digits. -/
namespace Erdos889.UpperPeriodic.OrderFivePage
open HighPanel

set_option exponentiation.threshold 100000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def rowBound (r : Row) := decide (0<r.q ∧ r.logs<2^(16*r.q) ∧
  r.logs &&& laneMask 16 r.q 7 = r.logs ∧ r.weights &&& laneMask 16 19 7 = r.weights)

private theorem all_bounds : rows.toList.all rowBound = true := by decide +kernel

private theorem bounds (r : Row) (mem : r∈rows.toList) :
    0<r.q ∧ r.logs<(2^16)^r.q ∧
    r.logs &&& laneMask 16 r.q 7 = r.logs ∧ r.weights &&& laneMask 16 19 7 = r.weights := by
  have ok := List.all_eq_true.mp all_bounds r mem
  unfold rowBound at ok
  simpa only [pow_mul] using of_decide_eq_true ok

def scalarDot (j b : ℕ) := (rows.toList.map (fun r =>
  digit 16 r.logs (b%r.q)*digit 16 r.weights j)).sum

theorem scalar_bound (j : Fin 19) (b : ℕ) : scalarDot j.val b < 2^16 := by
    have h := List.sum_le_card_nsmul (rows.toList.map (fun r =>
      digit 16 r.logs (b%r.q)*digit 16 r.weights j.val)) 49 (by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      obtain ⟨pos,_,ml,mw⟩ := bounds r hr
      exact Nat.mul_le_mul (digit_le_of_mask (by decide) (by decide) ml (Nat.mod_lt _ pos))
        (digit_le_of_mask (by decide) (by decide) mw j.isLt))
    have len : rows.toList.length=140 := by decide +kernel
    rw [List.length_map,len] at h
    exact h.trans_lt (by decide)

def plane (start len j : ℕ) := projectPage 16 len start rows.toList Row.q Row.logs
  (fun r => digit 16 r.weights j)

theorem plane_scalar (start len : ℕ) (j : Fin 19) (i : Fin len) :
    digit 16 (plane start len j.val) i.val = scalarDot j.val (start+i.val) := by
  unfold plane scalarDot
  apply project_lane 16 len start rows.toList Row.q Row.logs (fun r => digit 16 r.weights j.val)
    (fun r => digit 16 r.logs) (fun r mem => (bounds r mem).1)
  · exact fun _ _ _ _ => Nat.mod_lt _ (by decide)
  · exact fun r mem => encoded_word _ _ _ (bounds r mem).2.1
  · exact fun t _ => scalar_bound j (start+t)
  · exact i.isLt

theorem scalar_coordinates (j : Fin 19) (i : Fin 4096) :
    digit 16 ((reference[j.val]?).getD 0) i.val = scalarDot j.val (23088+i.val) := by
  rw [←checked j]
  exact plane_scalar _ _ j i

end Erdos889.UpperPeriodic.OrderFivePage
#print axioms Erdos889.UpperPeriodic.OrderFivePage.scalar_coordinates
