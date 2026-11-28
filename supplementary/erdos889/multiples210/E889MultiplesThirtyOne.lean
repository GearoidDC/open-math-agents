import E889Prime31Assembly
import E889NeighborClasses
import E889Fourteen
import E889SophieLater
import E889Proof31K28
import E889Proof31K30

/-! Every prime through 31 divides any further solution of Erdős 889. -/
namespace Erdos889.Multiples
open TreeVerifier

theorem all_primes_through_31 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 200560490130∣n :=
  through31_of_eight NeighborSquare.closes12 Fourteen.closed NeighborSquare.closes18 SophieLater.closes21
    NeighborSquare.closes24 SophieLater.closes26
    K28.closed K30.closed big sol

end Erdos889.Multiples
#print axioms Erdos889.Multiples.all_primes_through_31
