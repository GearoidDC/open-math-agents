import E889Interval347To419Catalog

/-! Common weight vectors for all least missing primes from 347 through 419. -/
namespace Erdos889.IntervalRank.B347To419
open HomogeneousDual UniformRank
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def sel383 : Array (ℕ × ℕ) := #[(1,263287),(0,90463),(0,67758),(1,10667),(0,73078),(0,51043),(0,5917),(3,1),(1,171263),(0,9577),(3,1),(3,1),(2,83375),(0,7132),(1,89849),(1,1),(2,1),(4,1),(0,173461),(0,43233),(0,57371),(4,1),(0,141881),(0,37008),(0,42179),(3,1),(1,1),(0,102199),(0,1811),(1,83813),(1,141887),(0,15454),(0,117809),(0,32966),(0,46381),(2,1),(2,1),(2,1),(0,38299),(0,101017),(0,0),(0,42914),(0,105701),(0,360211),(0,100899),(0,56563),(0,19189),(0,66611),(0,60355),(3,1),(2,1),(0,31873),(0,155063),(0,66961),(1,1),(1,1),(0,18329),(0,81451),(0,35577),(0,309299),(0,8527),(0,355639),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem choose383 : selectOK PreparedTables.book 383 pools sel383=true := by decide +kernel
theorem force383 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<383 → q∣n) : 383∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose383

private def sel389 : Array (ℕ × ℕ) := #[(1,2201),(4,1),(0,13477),(4,1),(0,53303),(4,1),(0,85031),(2,1),(0,39337),(0,85739),(0,20987),(4,1),(0,77618),(3,1),(0,22777),(1,17791),(6,1),(0,26771),(4,1),(1,1),(0,41323),(5,1),(0,11839),(0,76203),(4,1),(4,1),(1,176303),(1,354091),(5,1),(1,76537),(2,229777),(0,47416),(2,158341),(2,1),(0,8546),(2,20441),(0,31622),(0,335667),(1,23467),(1,276481),(0,0),(0,76724),(0,29599),(3,66823),(1,69569),(0,28073),(0,85909),(3,1),(0,90011),(1,68995),(0,29034),(3,1),(1,98369),(0,70871),(2,1),(0,96227),(1,80877),(0,346416),(0,153142),(0,224717),(0,17591),(0,337984),(0,104762),(0,1),(0,0),(0,0),(0,0),(0,0)]
private theorem choose389 : selectOK PreparedTables.book 389 pools sel389=true := by decide +kernel
theorem force389 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<389 → q∣n) : 389∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose389

private def sel397 : Array (ℕ × ℕ) := #[(2,1),(0,72973),(2,1),(5,1),(0,23962),(5,1),(0,25054),(2,157501),(0,45433),(0,104864),(0,44482),(0,39439),(0,44192),(0,31664),(4,1),(1,14971),(0,90151),(5,1),(1,17933),(0,80433),(2,1),(0,145289),(0,120761),(0,14533),(1,96469),(0,79539),(4,1),(5,1),(0,66833),(0,86551),(0,157961),(0,20324),(4,1),(0,68732),(0,69171),(0,1717),(0,45341),(0,136225),(0,51638),(0,39493),(0,1),(1,26963),(0,166321),(5,1),(3,48289),(2,1),(3,1),(0,37061),(4,1),(0,114707),(2,333413),(0,103133),(1,56181),(7,1),(6,1),(0,109042),(0,162944),(0,151103),(0,183992),(0,22530),(0,206710),(0,130491),(0,455702),(0,75895),(0,1),(0,0),(0,0),(0,0)]
private theorem choose397 : selectOK PreparedTables.book 397 pools sel397=true := by decide +kernel
theorem force397 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<397 → q∣n) : 397∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose397

private def sel401 : Array (ℕ × ℕ) := #[(1,1),(2,1),(0,29639),(0,9617),(2,1),(1,198847),(0,60678),(0,98027),(0,93451),(0,124354),(1,28319),(2,154753),(3,1),(0,9057),(1,70151),(0,20171),(0,45127),(0,87821),(2,67987),(4,1),(0,66988),(0,72439),(3,1),(1,188359),(1,266983),(0,9811),(1,177043),(6,1),(2,1),(0,111946),(0,178193),(3,1),(1,156529),(0,22546),(2,1),(0,62039),(0,75417),(0,29301),(0,23249),(2,1),(0,123373),(3,1),(4,1),(0,175471),(3,1),(1,12263),(2,83459),(0,41914),(5,1),(0,65900),(1,75293),(1,138811),(4,1),(5,108583),(0,46301),(2,1),(0,250681),(0,186919),(0,16616),(0,130717),(0,88237),(0,306110),(0,363836),(0,188351),(0,214277),(0,1),(0,0),(0,0)]
private theorem choose401 : selectOK PreparedTables.book 401 pools sel401=true := by decide +kernel
theorem force401 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<401 → q∣n) : 401∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose401

private def sel409 : Array (ℕ × ℕ) := #[(0,97063),(2,111889),(1,1),(1,159473),(0,39707),(6,1),(0,57741),(3,88883),(0,42863),(0,92725),(0,127958),(0,175823),(0,65964),(0,50447),(5,1),(0,12003),(7,1),(1,40169),(0,60497),(0,37203),(3,1),(2,1),(1,60131),(0,6703),(0,69613),(0,63508),(2,179051),(4,1),(0,42475),(4,1),(0,150641),(4,1),(3,55877),(0,76522),(0,77932),(0,67537),(0,35912),(0,39517),(0,31483),(0,53341),(1,1),(0,54368),(0,150473),(1,183419),(2,117071),(3,1),(3,186259),(4,1),(1,67435),(0,43733),(0,87099),(1,87830),(0,173023),(2,63755),(1,171839),(1,47417),(0,117188),(0,115868),(0,56727),(0,33444),(0,333977),(0,464188),(0,137683),(0,226401),(0,265958),(0,13552),(0,1),(0,0)]
private theorem choose409 : selectOK PreparedTables.book 409 pools sel409=true := by decide +kernel
theorem force409 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<409 → q∣n) : 409∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose409

private def sel419 : Array (ℕ × ℕ) := #[(3,1),(5,1),(1,112921),(2,99401),(0,65449),(0,39119),(0,63337),(2,47963),(2,1),(2,1),(1,12539),(0,6691),(0,53969),(4,1),(0,150509),(1,98759),(2,186743),(0,71431),(5,1),(0,19321),(4,1),(2,166043),(1,139697),(2,1),(5,1),(0,6056),(0,72823),(0,242239),(2,81911),(5,1),(3,54589),(0,126458),(3,1),(0,8306),(0,37696),(1,172343),(3,1),(0,53113),(0,57924),(4,1),(0,133447),(0,48289),(0,26517),(3,1),(0,53751),(1,74747),(1,45217),(0,115513),(0,49699),(0,69514),(3,1),(0,20171),(0,105249),(5,1),(2,156787),(0,132521),(0,245624),(0,65403),(0,129654),(0,77255),(0,255134),(0,152922),(0,422189),(0,205231),(0,49824),(0,240276),(0,54923),(0,1)]
private theorem choose419 : selectOK PreparedTables.book 419 pools sel419=true := by decide +kernel
theorem force419 {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<419 → q∣n) : 419∣n := by
  exact UniformRank.force PreparedTables.trusted (u:=8) big sol (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) prior checked supports choose419

end Erdos889.IntervalRank.B347To419
#print axioms Erdos889.IntervalRank.B347To419.force383
