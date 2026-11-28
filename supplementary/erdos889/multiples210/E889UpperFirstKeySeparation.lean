import E889UpperPrimeKeys23088
import E889UpperKeySeparation

/-! Projective distinction of all ordinary prime columns on the first
upper page, without any discrete-log character assumption. -/
namespace Erdos889.UpperPeriodic.PrimeKeys.Page23088

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem nodup : (entries.map Prod.snd).Nodup := by decide +kernel

theorem separates {p r : ℕ} (pp : 23088≤p ∧ p<27184 ∧ p.Prime)
    (rp : 23088≤r ∧ r<27184 ∧ r.Prime) (ne : p≠r) :
    ProjectiveSieve.key (fieldColumn p) ≠ ProjectiveSieve.key (fieldColumn r) :=
  local_different (by decide) (by decide) coverage certified nodup pp rp ne

end Erdos889.UpperPeriodic.PrimeKeys.Page23088
#print axioms Erdos889.UpperPeriodic.PrimeKeys.Page23088.separates
