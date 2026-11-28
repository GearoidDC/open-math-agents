import E889CycloPacket

/-! The three quadratic-character cases at 43. -/

namespace Erdos889.PackedCyclo.P43
open CycloPacket ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def cell34 : Cell := ⟨3,
  ⟨34,43,608500527054420,![2,17,43],![1,1,0],[(7,6),(13,8),(19,15)],[(5,4),(13,8),(41,34)]⟩,
  ⟨[2,17],[(2,43),(17,19),(34,3)]⟩, ⟨[],[]⟩⟩
theorem closes34 : EmptyClass 13082761331670030 608500527054420 := close cell34 (by decide +kernel)

end Erdos889.PackedCyclo.P43

namespace Erdos889.PackedCyclo.P43
open CycloPacket ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def cell39 : Cell := ⟨3,
  ⟨39,43,6085005270544200,![3,13,43],![1,1,0],[(7,4),(19,1),(37,2)],[(5,4),(17,5),(29,10)]⟩,
  ⟨[2,73],[(2,43),(73,17),(146,5)]⟩, ⟨[73],[(73,5)]⟩⟩
theorem closes39 : EmptyClass 13082761331670030 6085005270544200 := close cell39 (by decide +kernel)

end Erdos889.PackedCyclo.P43

namespace Erdos889.PackedCyclo.P43
open CycloPacket ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def cell42 : Cell := ⟨4,
  ⟨42,43,1521251317636050,![2,3,7,43],![1,1,1,0],[(13,3),(19,4),(31,11),(37,5)],[(5,2),(13,3),(17,8),(29,13)]⟩,
  ⟨[2,73],[(2,43),(73,17),(146,5)]⟩, ⟨[73],[(73,5)]⟩⟩
theorem closes42 : EmptyClass 13082761331670030 1521251317636050 := close cell42 (by decide +kernel)

end Erdos889.PackedCyclo.P43
#print axioms Erdos889.PackedCyclo.P43.closes42
