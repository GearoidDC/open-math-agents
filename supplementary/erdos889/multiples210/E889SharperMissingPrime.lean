import E889PrimorialBlocks0
import E889PrimorialBlocks1
import E889PrimorialBlocks2
import E889PrimorialBlocks3
import E889PrimorialBlocks4
import E889PrimorialBlocks5
import E889PrimorialBlocks6
import E889PrimorialBlocks7

/-! A product of distinct primes reaches the solution-size bound at 451793. -/
namespace Erdos889.PrimorialCertificate
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 700000

private def whole := (((Group0.value * Group1.value) * (Group2.value * Group3.value)) * ((Group4.value * Group5.value) * (Group6.value * Group7.value)))
private theorem cert : Block 0 451793 whole :=
  (join (lo:=0) (mid:=211543) (hi:=451793) (by decide) (by decide) (join (lo:=0) (mid:=98563) (hi:=211543) (by decide) (by decide) (join (lo:=0) (mid:=45631) (hi:=98563) (by decide) (by decide) Group0.cert Group1.cert) (join (lo:=98563) (mid:=154127) (hi:=211543) (by decide) (by decide) Group2.cert Group3.cert)) (join (lo:=211543) (mid:=330047) (hi:=451793) (by decide) (by decide) (join (lo:=211543) (mid:=270337) (hi:=330047) (by decide) (by decide) Group4.cert Group5.cert) (join (lo:=330047) (mid:=390961) (hi:=451793) (by decide) (by decide) Group6.cert Group7.cert)))

theorem threshold : 2^650917 < primorial 451793 :=
  lt_of_lt_of_le (by decide +kernel : 2^650917 < whole) (le_primorial cert)

theorem first_missing {n : ℕ} (pos : 0<n) (upper : n<2^650917) :
    ∃ p : ℕ, p.Prime ∧ p≤451793 ∧ ¬p∣n ∧ ∀ q : ℕ, q.Prime → q<p → q∣n := by
  obtain ⟨p,pp,_,miss,first⟩ := MissingPrimeCap.first_missing pos upper
  refine ⟨p,pp,?_,miss,first⟩
  by_contra! bad
  have sub : Nat.primesLE 451793 ⊆ n.primeFactors := by
    intro q h
    obtain ⟨le,pq⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primeFactors.mpr ⟨pq,first q pq (le.trans_lt bad),pos.ne'⟩
  have div : primorial 451793 ∣ n := by
    rw [primorial_eq_prod_primesLE]
    exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos div)) (upper.trans threshold)

end Erdos889.PrimorialCertificate
#print axioms Erdos889.PrimorialCertificate.first_missing
