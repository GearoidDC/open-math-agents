import E889PrimitivePacket

/-! Root exclusions from pairs of primitive divisors. -/
namespace Erdos889.PrimitivePacket.P43
open ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def cell22 : Cell := ⟨⟨22,43,5780755007016990,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(11,⟨1,[(5,6),(7,4),(17,3),(37,4)]⟩),(43,⟨1,[(5,3),(13,3),(17,9),(19,4),(37,8)]⟩)]⟩,8,24⟩
theorem closes22 : EmptyClass 13082761331670030 5780755007016990 := Cell.close cell22 (by decide +kernel)

private def cell23 : Cell := ⟨⟨23,43,4259503689380940,12,[(23,⟨1,[(5,6),(7,8),(17,9)]⟩),(43,⟨1,[(29,9),(31,4)]⟩)]⟩,8,24⟩
theorem closes23 : EmptyClass 13082761331670030 4259503689380940 := Cell.close cell23 (by decide +kernel)

private def cell24 : Cell := ⟨⟨24,43,2738252371744890,12,[(2,⟨1,[(5,6),(13,3),(17,6),(19,4),(31,8)]⟩),(3,⟨1,[(5,6),(13,4),(17,3),(19,4),(37,4)]⟩),(43,⟨1,[(5,3),(13,7),(17,3),(19,8)]⟩)]⟩,8,24⟩
theorem closes24 : EmptyClass 13082761331670030 2738252371744890 := Cell.close cell24 (by decide +kernel)

private def cell25 : Cell := ⟨⟨25,43,1217001054108840,12,[(5,⟨1,[(17,9),(29,6),(37,8)]⟩),(43,⟨1,[(17,6),(19,4),(29,9),(37,4)]⟩)]⟩,8,24⟩
theorem closes25 : EmptyClass 13082761331670030 1217001054108840 := Cell.close cell25 (by decide +kernel)

private def cell26 : Cell := ⟨⟨26,43,12778511068142820,30,[(2,⟨1,[(3,15),(7,20),(11,6),(31,12),(41,12)]⟩),(13,⟨1,[(7,20),(17,15),(31,18),(37,20),(41,3)]⟩),(43,⟨1,[(11,24),(19,10),(23,15),(37,20),(41,6)]⟩)]⟩,20,60⟩
theorem closes26 : EmptyClass 13082761331670030 12778511068142820 := Cell.close cell26 (by decide +kernel)

private def cell27 : Cell := ⟨⟨27,43,11257259750506770,12,[(3,⟨1,[(5,6),(17,3),(37,8)]⟩),(43,⟨1,[(5,9),(17,9),(19,4),(37,4)]⟩)]⟩,8,24⟩
theorem closes27 : EmptyClass 13082761331670030 11257259750506770 := Cell.close cell27 (by decide +kernel)

private def cell28 : Cell := ⟨⟨28,43,9736008432870720,12,[(2,⟨1,[(13,7),(17,9),(19,4),(37,8)]⟩),(7,⟨1,[(5,6),(13,4),(17,9),(19,4),(37,4)]⟩),(43,⟨1,[(5,9),(13,11),(17,6),(37,4)]⟩)]⟩,8,24⟩
theorem closes28 : EmptyClass 13082761331670030 9736008432870720 := Cell.close cell28 (by decide +kernel)

private def cell29 : Cell := ⟨⟨29,43,8214757115234670,12,[(29,⟨3,[(5,18),(17,27),(37,16)]⟩),(43,⟨1,[(5,3),(17,6),(31,4)]⟩)]⟩,8,24⟩
theorem closes29 : EmptyClass 13082761331670030 8214757115234670 := Cell.close cell29 (by decide +kernel)

private def cell30 : Cell := ⟨⟨30,43,6693505797598620,12,[(2,⟨1,[(7,4),(13,7),(17,3),(19,4),(29,6),(41,9)]⟩),(3,⟨1,[(13,4),(17,6),(19,4),(29,6),(37,4),(41,3)]⟩),(5,⟨1,[(7,4),(17,3),(37,4),(41,3)]⟩),(43,⟨1,[(7,4),(13,7),(17,6),(19,8),(37,1)]⟩)]⟩,8,24⟩
theorem closes30 : EmptyClass 13082761331670030 6693505797598620 := Cell.close cell30 (by decide +kernel)

private def cell31 : Cell := ⟨⟨31,43,5172254479962570,12,[(31,⟨1,[(5,6),(7,4),(17,9)]⟩),(43,⟨1,[(5,3),(19,4)]⟩)]⟩,8,24⟩
theorem closes31 : EmptyClass 13082761331670030 5172254479962570 := Cell.close cell31 (by decide +kernel)

end Erdos889.PrimitivePacket.P43
#print axioms Erdos889.PrimitivePacket.P43.closes31
