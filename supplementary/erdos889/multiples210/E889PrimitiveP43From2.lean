import E889PrimitivePacket

/-! Root exclusions from pairs of primitive divisors. -/
namespace Erdos889.PrimitivePacket.P43
open ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def cell2 : Cell := ⟨⟨2,43,10040258696397930,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(43,⟨2,[(13,6),(17,3),(19,8),(37,16)]⟩)]⟩,8,24⟩
theorem closes2 : EmptyClass 13082761331670030 10040258696397930 := Cell.close cell2 (by decide +kernel)

private def cell3 : Cell := ⟨⟨3,43,8519007378761880,12,[(3,⟨1,[(5,6),(17,3),(37,8)]⟩),(43,⟨1,[(5,9),(17,9),(19,4),(37,4)]⟩)]⟩,8,24⟩
theorem closes3 : EmptyClass 13082761331670030 8519007378761880 := Cell.close cell3 (by decide +kernel)

private def cell4 : Cell := ⟨⟨4,43,6997756061125830,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(43,⟨2,[(13,6),(17,3),(19,8),(37,16)]⟩)]⟩,8,24⟩
theorem closes4 : EmptyClass 13082761331670030 6997756061125830 := Cell.close cell4 (by decide +kernel)

private def cell5 : Cell := ⟨⟨5,43,5476504743489780,12,[(5,⟨1,[(17,9),(29,6),(37,8)]⟩),(43,⟨1,[(17,6),(19,4),(29,9),(37,4)]⟩)]⟩,8,24⟩
theorem closes5 : EmptyClass 13082761331670030 5476504743489780 := Cell.close cell5 (by decide +kernel)

private def cell6 : Cell := ⟨⟨6,43,3955253425853730,12,[(2,⟨1,[(5,6),(13,3),(17,6),(19,4),(31,8)]⟩),(3,⟨1,[(5,6),(13,4),(17,3),(19,4),(37,4)]⟩),(43,⟨1,[(5,3),(13,7),(17,3),(19,8)]⟩)]⟩,8,24⟩
theorem closes6 : EmptyClass 13082761331670030 3955253425853730 := Cell.close cell6 (by decide +kernel)

private def cell7 : Cell := ⟨⟨7,43,2434002108217680,12,[(7,⟨1,[(5,6),(17,9),(37,8)]⟩),(43,⟨1,[(19,4),(29,9)]⟩)]⟩,8,24⟩
theorem closes7 : EmptyClass 13082761331670030 2434002108217680 := Cell.close cell7 (by decide +kernel)

private def cell8 : Cell := ⟨⟨8,43,912750790581630,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(43,⟨2,[(13,6),(17,3),(19,8),(37,16)]⟩)]⟩,8,24⟩
theorem closes8 : EmptyClass 13082761331670030 912750790581630 := Cell.close cell8 (by decide +kernel)

private def cell9 : Cell := ⟨⟨9,43,12474260804615610,12,[(3,⟨1,[(5,6),(17,3),(37,8)]⟩),(43,⟨1,[(5,9),(17,9),(19,4),(37,4)]⟩)]⟩,8,24⟩
theorem closes9 : EmptyClass 13082761331670030 12474260804615610 := Cell.close cell9 (by decide +kernel)

private def cell10 : Cell := ⟨⟨10,43,10953009486979560,12,[(2,⟨1,[(7,4),(13,3),(17,9),(37,8)]⟩),(5,⟨1,[(7,4),(17,3),(37,10)]⟩),(43,⟨1,[(7,4),(13,9),(17,9),(19,4),(29,9)]⟩)]⟩,8,24⟩
theorem closes10 : EmptyClass 13082761331670030 10953009486979560 := Cell.close cell10 (by decide +kernel)

private def cell11 : Cell := ⟨⟨11,43,9431758169343510,12,[(11,⟨1,[(5,6),(7,4),(17,3)]⟩),(43,⟨1,[(5,3),(19,4)]⟩)]⟩,8,24⟩
theorem closes11 : EmptyClass 13082761331670030 9431758169343510 := Cell.close cell11 (by decide +kernel)

end Erdos889.PrimitivePacket.P43
#print axioms Erdos889.PrimitivePacket.P43.closes11
