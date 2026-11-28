import E889PrimitivePacket

/-! Root exclusions from pairs of primitive divisors. -/
namespace Erdos889.PrimitivePacket.P43
open ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def cell12 : Cell := ⟨⟨12,43,7910506851707460,12,[(2,⟨1,[(5,6),(13,3),(17,6),(19,4),(31,8)]⟩),(3,⟨1,[(5,6),(13,4),(17,3),(19,4),(37,4)]⟩),(43,⟨1,[(5,3),(13,7),(17,3),(19,8)]⟩)]⟩,8,24⟩
theorem closes12 : EmptyClass 13082761331670030 7910506851707460 := Cell.close cell12 (by decide +kernel)

private def cell13 : Cell := ⟨⟨13,43,6389255534071410,24,[(13,⟨1,[(17,21),(37,8),(41,3)]⟩),(43,⟨2,[(17,21),(19,32),(37,16),(41,36)]⟩)]⟩,16,48⟩
theorem closes13 : EmptyClass 13082761331670030 6389255534071410 := Cell.close cell13 (by decide +kernel)

private def cell14 : Cell := ⟨⟨14,43,4868004216435360,12,[(2,⟨1,[(13,7),(17,9),(19,4),(37,8)]⟩),(7,⟨1,[(5,6),(13,4),(17,9),(19,4),(37,4)]⟩),(43,⟨1,[(5,9),(13,11),(17,6),(37,4)]⟩)]⟩,8,24⟩
theorem closes14 : EmptyClass 13082761331670030 4868004216435360 := Cell.close cell14 (by decide +kernel)

private def cell15 : Cell := ⟨⟨15,43,3346752898799310,12,[(3,⟨1,[(7,8),(17,6),(29,6),(37,4),(41,3)]⟩),(5,⟨1,[(7,4),(17,3),(37,4),(41,3)]⟩),(43,⟨1,[(19,4),(29,3),(37,4),(41,3)]⟩)]⟩,8,24⟩
theorem closes15 : EmptyClass 13082761331670030 3346752898799310 := Cell.close cell15 (by decide +kernel)

private def cell16 : Cell := ⟨⟨16,43,1825501581163260,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(43,⟨2,[(13,6),(17,3),(19,8),(37,16)]⟩)]⟩,8,24⟩
theorem closes16 : EmptyClass 13082761331670030 1825501581163260 := Cell.close cell16 (by decide +kernel)

private def cell17 : Cell := ⟨⟨17,43,304250263527210,60,[(17,⟨1,[(5,30),(11,24),(37,40),(41,15)]⟩),(43,⟨1,[(5,45),(11,48),(19,40),(31,24),(37,20),(41,15)]⟩)]⟩,24,40⟩
theorem closes17 : EmptyClass 13082761331670030 304250263527210 := Cell.close cell17 (by decide +kernel)

private def cell18 : Cell := ⟨⟨18,43,11865760277561190,12,[(2,⟨1,[(5,6),(13,3),(17,6),(19,4),(31,8)]⟩),(3,⟨1,[(5,6),(13,4),(17,3),(19,4),(37,4)]⟩),(43,⟨1,[(5,3),(13,7),(17,3),(19,8)]⟩)]⟩,8,24⟩
theorem closes18 : EmptyClass 13082761331670030 11865760277561190 := Cell.close cell18 (by decide +kernel)

private def cell19 : Cell := ⟨⟨19,43,10344508959925140,24,[(19,⟨1,[(17,21),(37,8),(41,3)]⟩),(43,⟨2,[(13,16),(17,27),(37,32),(41,6)]⟩)]⟩,16,48⟩
theorem closes19 : EmptyClass 13082761331670030 10344508959925140 := Cell.close cell19 (by decide +kernel)

private def cell20 : Cell := ⟨⟨20,43,8823257642289090,12,[(2,⟨1,[(7,4),(13,3),(17,9),(37,8)]⟩),(5,⟨1,[(7,4),(17,3),(37,10)]⟩),(43,⟨1,[(7,4),(13,9),(17,9),(19,4),(29,9)]⟩)]⟩,8,24⟩
theorem closes20 : EmptyClass 13082761331670030 8823257642289090 := Cell.close cell20 (by decide +kernel)

private def cell21 : Cell := ⟨⟨21,43,7302006324653040,12,[(3,⟨1,[(13,3),(17,9),(19,4),(31,8),(37,8)]⟩),(7,⟨1,[(5,9),(19,8),(29,9),(31,4)]⟩),(43,⟨1,[(5,9),(17,9),(31,4),(37,4)]⟩)]⟩,8,24⟩
theorem closes21 : EmptyClass 13082761331670030 7302006324653040 := Cell.close cell21 (by decide +kernel)

end Erdos889.PrimitivePacket.P43
#print axioms Erdos889.PrimitivePacket.P43.closes21
