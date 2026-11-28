import E889PrimitivePacket

/-! Root exclusions from pairs of primitive divisors. -/
namespace Erdos889.PrimitivePacket.P43
open ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def cell32 : Cell := ⟨⟨32,43,3651003162326520,12,[(2,⟨1,[(13,3),(17,9),(37,4)]⟩),(43,⟨2,[(13,6),(17,3),(19,8),(37,16)]⟩)]⟩,8,24⟩
theorem closes32 : EmptyClass 13082761331670030 3651003162326520 := Cell.close cell32 (by decide +kernel)

private def cell33 : Cell := ⟨⟨33,43,2129751844690470,12,[(3,⟨1,[(13,3),(17,9),(37,8)]⟩),(11,⟨1,[(5,9),(7,4),(29,9),(37,4)]⟩),(43,⟨1,[(17,6),(19,4),(37,7)]⟩)]⟩,8,24⟩
theorem closes33 : EmptyClass 13082761331670030 2129751844690470 := Cell.close cell33 (by decide +kernel)

private def cell35 : Cell := ⟨⟨35,43,12170010541088400,12,[(5,⟨1,[(13,8),(17,3),(19,8),(37,4),(41,9)]⟩),(7,⟨1,[(13,4),(17,6),(19,4),(29,6),(37,4),(41,9)]⟩),(43,⟨1,[(13,4),(17,6),(19,8),(29,9),(37,8),(41,6)]⟩)]⟩,8,24⟩
theorem closes35 : EmptyClass 13082761331670030 12170010541088400 := Cell.close cell35 (by decide +kernel)

private def cell36 : Cell := ⟨⟨36,43,10648759223452350,12,[(2,⟨1,[(5,6),(13,3),(17,6),(19,4),(31,8)]⟩),(3,⟨1,[(5,6),(13,4),(17,3),(19,4),(37,4)]⟩),(43,⟨1,[(5,3),(13,7),(17,3),(19,8)]⟩)]⟩,8,24⟩
theorem closes36 : EmptyClass 13082761331670030 10648759223452350 := Cell.close cell36 (by decide +kernel)

private def cell37 : Cell := ⟨⟨37,43,9127507905816300,60,[(37,⟨1,[(5,30),(7,20),(11,48),(17,15)]⟩),(43,⟨2,[(19,80),(31,48),(41,45)]⟩)]⟩,40,120⟩
theorem closes37 : EmptyClass 13082761331670030 9127507905816300 := Cell.close cell37 (by decide +kernel)

private def cell38 : Cell := ⟨⟨38,43,7606256588180250,60,[(2,⟨1,[(7,40),(11,36),(13,15),(31,24),(37,20),(41,9)]⟩),(19,⟨1,[(7,40),(17,45),(31,12),(37,40),(41,27)]⟩),(43,⟨2,[(11,48),(13,70),(17,15),(31,96),(37,80),(41,48)]⟩)]⟩,40,120⟩
theorem closes38 : EmptyClass 13082761331670030 7606256588180250 := Cell.close cell38 (by decide +kernel)

private def cell40 : Cell := ⟨⟨40,43,4563753952908150,60,[(2,⟨1,[(7,40),(11,36),(13,15),(17,45),(31,48),(37,20),(41,48)]⟩),(5,⟨1,[(7,40),(17,15),(31,48),(37,10),(41,48)]⟩),(43,⟨1,[(7,40),(11,24),(13,45),(17,45),(19,40),(29,45),(31,36),(41,12)]⟩)]⟩,40,120⟩
theorem closes40 : EmptyClass 13082761331670030 4563753952908150 := Cell.close cell40 (by decide +kernel)

private def cell41 : Cell := ⟨⟨41,43,3042502635272100,180,[(41,⟨1,[(5,90),(11,72),(17,135),(37,140)]⟩),(43,⟨1,[(5,135),(11,108),(19,40),(31,144),(37,100)]⟩)]⟩,120,360⟩
theorem closes41 : EmptyClass 13082761331670030 3042502635272100 := Cell.close cell41 (by decide +kernel)

end Erdos889.PrimitivePacket.P43
#print axioms Erdos889.PrimitivePacket.P43.closes41
