import E889SecondMissing
import Mathlib.NumberTheory.Primorial

/-! The factors at a first hit can be recovered from one gcd in the CRT
class, provided its modulus includes the first-hit prime and all smaller
primes up to the offset. -/
namespace Erdos889.GcdSupport
open Finset

theorem at_hit {n D R q d : ℕ} (sol : v_l 1 n=1) (crt : Nat.ModEq D n R)
    (pos : 0<d) (lt : d<q) (pq : q.Prime) (dq : q∣D) (hit : q∣R+d)
    (prior : primorial d∣D) (nonzero : D≠0) :
    (n+d).primeFactors = (D.gcd (R+d)).primeFactors := by
  have actual := Nat.modEq_zero_iff_dvd.mp
    (((crt.of_dvd dq).add_right d).trans (Nat.modEq_zero_iff_dvd.mpr hit))
  have sub : (n+d).primeFactors ⊆ D.primeFactors := by
    rw [SecondMissing.recursive_support sol pq pos lt actual]
    intro b hb
    rcases mem_insert.mp hb with rfl|small
    · exact pq.mem_primeFactors dq nonzero
    · obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp (mem_filter.mp small).1
      exact prime.mem_primeFactors ((prime.dvd_primorial_iff.mpr le).trans prior) nonzero
  rw [Nat.gcd_comm D, ← (crt.add_right d).gcd_eq,
      Nat.primeFactors_gcd (Nat.add_pos_right n pos).ne' nonzero, inter_eq_left.mpr sub]

/-- Check a proposed support by multiplying its prime bases and taking one
gcd. This also avoids factoring a potentially very large CRT representative. -/
theorem explicit {n D R q d : ℕ} (sol : v_l 1 n=1) (crt : Nat.ModEq D n R)
    (pos : 0<d) (lt : d<q) (pq : q.Prime) (dq : q∣D) (hit : q∣R+d)
    (prior : primorial d∣D) (nonzero : D≠0) (s : Finset ℕ)
    (primes : ∀ b∈s, b.Prime) (value : D.gcd (R+d) = ∏ b∈s, b) :
    (n+d).primeFactors = s := by
  rw [at_hit sol crt pos lt pq dq hit prior nonzero, value, Nat.primeFactors_prod primes]

end Erdos889.GcdSupport
#print axioms Erdos889.GcdSupport.at_hit
#print axioms Erdos889.GcdSupport.explicit
