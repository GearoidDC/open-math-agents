import E889Proof31K28
import E889SixthOffsets

/-! Seven remaining possible first offsets for a missing 31. -/
namespace Erdos889.Prime31Offsets
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

theorem excludes28 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : ¬31∣n+28 := by
  intro hit
  have left : Nat.ModEq 6469693230 n 148802944290 :=
    (Nat.modEq_zero_iff_dvd.mpr (Multiples.all_primes_through_29 big sol)).trans
      (Nat.modEq_zero_iff_dvd.mpr (by decide : 6469693230∣148802944290)).symm
  have right : Nat.ModEq 31 n 148802944290 := Nat.ModEq.add_right_cancel' 28
    ((Nat.modEq_zero_iff_dvd.mpr hit).trans (Nat.modEq_zero_iff_dvd.mpr (by decide : 31∣148802944290+28)).symm)
  exact TreeVerifier.K28.closed big sol
    ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 6469693230 31)).mp ⟨left,right⟩)

theorem remaining {n k : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (pos : 0<k) (lt : k<31) (hit : 31∣n+k) : k ∈ [12,14,18,21,24,26,30] := by
  have prior := SixthOffsets.remaining big sol pos lt hit
  have gone : k≠28 := fun h => excludes28 big sol (h ▸ hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior ⊢
  tauto

end Erdos889.Prime31Offsets
#print axioms Erdos889.Prime31Offsets.remaining