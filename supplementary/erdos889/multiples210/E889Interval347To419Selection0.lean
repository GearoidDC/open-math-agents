import E889Interval347To419Catalog

/-! Common weight vectors for all least missing primes from 347 through 419. -/
namespace Erdos889.IntervalRank.B347To419
open HomogeneousDual UniformRank
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def sel347 : Array (ℕ × ℕ) := #[(0,35909),(0,6481),(0,67996),(0,14393),(1,1),(2,1),(1,1),(0,1),(0,1),(0,1),(2,1),(0,0),(0,1),(0,1),(2,1),(0,1),(3,1),(0,1),(1,1),(2,1),(1,499),(3,1),(0,110923),(1,1),(0,70201),(1,1),(0,238547),(0,0),(1,1),(0,224992),(1,1),(0,1),(0,1),(1,1),(0,10239),(1,1),(0,1),(1,1),(0,1),(1,238753),(0,0),(1,44459),(1,1),(0,54217),(0,34701),(2,14317),(1,1),(0,1),(2,4885),(2,1),(0,1),(0,1),(3,1),(1,11975),(0,235187),(0,1),(0,138763),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose347 : selectOK PreparedTables.book 347 pools sel347=true := by decide +kernel
theorem force347 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<347 → q∣n) : 347∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose347

private def sel349 : Array (ℕ × ℕ) := #[(0,152731),(1,1),(0,1),(0,1),(0,35149),(0,1),(0,65628),(1,1),(1,1),(1,1),(0,103937),(0,0),(1,1),(0,10418),(2,87331),(2,1),(1,1),(1,52541),(1,186727),(0,50703),(0,1),(0,1),(0,1),(0,80823),(1,1),(0,1),(0,1),(2,1),(1,7237),(0,1),(0,1),(0,509),(1,1),(0,62632),(0,1),(0,1),(0,1046),(1,114049),(0,10653),(1,1),(0,0),(0,1),(0,1),(2,1),(0,1),(0,1),(1,23651),(0,152),(0,1),(0,1),(0,92578),(0,6003),(0,1),(1,1),(0,1),(1,54867),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose349 : selectOK PreparedTables.book 349 pools sel349=true := by decide +kernel
theorem force349 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<349 → q∣n) : 349∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose349

private def sel353 : Array (ℕ × ℕ) := #[(0,1),(1,345409),(0,78002),(3,1),(0,52592),(1,188161),(0,1),(1,161159),(3,1),(3,1),(0,1),(0,0),(2,1),(0,82714),(0,167149),(3,1),(0,1),(2,1),(0,1),(0,39757),(0,52366),(1,1),(0,174959),(0,12162),(0,1),(0,56744),(3,1),(3,1),(3,1),(1,1),(2,1),(0,92821),(0,138337),(0,1),(1,1),(3,1),(1,1),(0,1),(3,1),(0,1),(0,0),(1,1),(2,1),(0,225851),(1,1),(0,28197),(2,1),(2,1),(1,1),(0,115132),(0,58033),(0,8105),(2,84731),(0,1),(3,1),(0,98132),(0,56239),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose353 : selectOK PreparedTables.book 353 pools sel353=true := by decide +kernel
theorem force353 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<353 → q∣n) : 353∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose353

private def sel359 : Array (ℕ × ℕ) := #[(0,87944),(0,1),(0,25569),(1,62723),(0,1),(0,68387),(2,1),(0,75497),(2,154489),(0,145885),(1,1),(0,1),(0,61554),(1,1),(0,1),(0,69281),(1,32497),(0,138839),(2,1),(0,1),(0,33304),(1,275809),(2,1),(0,1),(0,59483),(2,1),(0,213737),(0,1),(0,1),(2,1),(1,317623),(0,141145),(1,43993),(0,15031),(0,61552),(1,51943),(1,38891),(0,311589),(2,70121),(0,92747),(0,0),(0,103963),(2,133541),(0,1),(2,1),(2,78329),(0,1),(0,20575),(2,1),(1,93515),(1,75703),(0,58347),(1,1),(3,1),(0,19519),(0,94310),(1,84228),(0,89719),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose359 : selectOK PreparedTables.book 359 pools sel359=true := by decide +kernel
theorem force359 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<359 → q∣n) : 359∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose359

private def sel367 : Array (ℕ × ℕ) := #[(0,84862),(0,74303),(0,10851),(0,56383),(0,54048),(1,1),(1,57284),(0,18299),(2,128537),(4,1),(0,111491),(1,1),(1,45145),(0,43501),(1,1),(0,18124),(0,42271),(0,29459),(3,1),(1,101111),(1,1),(1,237163),(0,153781),(1,232871),(2,1),(0,79242),(1,154067),(4,42109),(0,11371),(3,1),(0,80429),(1,1),(0,147449),(0,21254),(0,32913),(0,129013),(0,4338),(1,38779),(1,1),(1,295259),(0,0),(1,83507),(1,133627),(1,1),(4,1),(0,91151),(0,52753),(0,98486),(3,1),(1,1),(0,79174),(2,1),(2,1),(4,1),(4,1),(0,119989),(0,94907),(0,340479),(0,87236),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose367 : selectOK PreparedTables.book 367 pools sel367=true := by decide +kernel
theorem force367 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<367 → q∣n) : 367∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose367

private def sel373 : Array (ℕ × ℕ) := #[(0,18157),(1,571),(0,82711),(1,1),(0,75879),(3,1),(0,9084),(2,59641),(1,168853),(2,961),(0,26423),(1,162619),(0,72978),(2,1),(3,1),(0,33521),(4,1),(3,1),(0,100379),(3,1),(0,44257),(0,15941),(1,1),(0,22889),(0,77573),(1,81932),(0,273457),(0,231619),(4,1),(0,180679),(3,1),(0,148745),(2,1),(0,57041),(0,67282),(4,1),(0,5158),(1,35125),(2,1),(3,1),(0,0),(2,1),(0,192123),(4,1),(0,111369),(2,88763),(0,6931),(1,1),(1,45995),(0,21718),(1,1),(2,65027),(0,50229),(6,1),(5,1),(0,75349),(0,184034),(0,187548),(0,77305),(0,55780),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose373 : selectOK PreparedTables.book 373 pools sel373=true := by decide +kernel
theorem force373 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<373 → q∣n) : 373∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose373

private def sel379 : Array (ℕ × ℕ) := #[(0,125303),(3,1),(0,30542),(2,1),(0,1999),(0,34351),(0,14281),(1,145273),(0,159109),(0,78535),(0,99035),(2,1),(0,53044),(0,46721),(1,127459),(0,25213),(5,1),(1,1),(0,108257),(0,78957),(0,46454),(0,250573),(0,126299),(0,62287),(3,1),(0,56403),(2,1),(1,1),(0,61739),(0,94309),(1,272171),(2,1),(0,96053),(1,70341),(1,478409),(2,177083),(0,46383),(0,200737),(0,58726),(2,142211),(0,0),(0,98234),(3,1),(1,68429),(0,4639),(1,1),(0,9149),(1,81569),(0,48809),(1,210955),(0,102703),(1,1),(0,192585),(2,1),(0,69599),(1,60449),(1,1),(0,115027),(0,58073),(0,416983),(0,400612),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose379 : selectOK PreparedTables.book 379 pools sel379=true := by decide +kernel
theorem force379 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<379 → q∣n) : 379∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose379

end Erdos889.IntervalRank.B347To419
#print axioms Erdos889.IntervalRank.B347To419.force347
