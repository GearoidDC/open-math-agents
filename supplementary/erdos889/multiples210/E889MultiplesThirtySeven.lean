import E889Prime37Assembly
import E889ShortTwelfth37K34

/-! All primes through 37 divide every solution greater than 330. -/
namespace Erdos889.Multiples

theorem all_primes_through_37 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 7420738134810∣n :=
  through37_of_34 ShortTwelfth.P37K34.closed big sol

end Erdos889.Multiples
#print axioms Erdos889.Multiples.all_primes_through_37
