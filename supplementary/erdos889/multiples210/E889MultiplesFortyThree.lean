import E889ForestPrime41
import E889Mixed43
import E889MultiplesThirtySeven

/-! All primes through 43 divide a hypothetical solution larger than 330. -/
namespace Erdos889.Multiples

theorem all_primes_through_41 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 304250263527210∣n :=
  Forest.P41.divide big sol (all_primes_through_37 big sol)

theorem all_primes_through_43 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 13082761331670030∣n :=
  Mixed43.divide big sol (all_primes_through_41 big sol)

end Erdos889.Multiples
#print axioms Erdos889.Multiples.all_primes_through_43
