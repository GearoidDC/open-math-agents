import E889PackedTwelfth

/-! Direct twelfth-power certificates at the prime 37. -/
namespace Erdos889.ShortPacket37
open PowerResidues ResidueBranches
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def p2 : Packet 2 := ⟨2,37,4011209802600,![2,37],![1,0],[(7,2),(19,2)],[(5,2),(17,2)]⟩
theorem closed2 : EmptyClass 7420738134810 4011209802600 :=
  (p2).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p3 : Packet 2 := ⟨3,37,6016814703900,![3,37],![1,0],[(7,3),(13,3)],[(5,3),(13,3)]⟩
theorem closed3 : EmptyClass 7420738134810 6016814703900 :=
  (p3).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p4 : Packet 2 := ⟨4,37,601681470390,![2,37],![2,0],[(7,4),(19,4)],[(5,4),(17,4)]⟩
theorem closed4 : EmptyClass 7420738134810 601681470390 :=
  (p4).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p5 : Packet 2 := ⟨5,37,2607286371690,![5,37],![1,0],[(7,5),(13,5)],[(13,5),(29,5)]⟩
theorem closed5 : EmptyClass 7420738134810 2607286371690 :=
  (p5).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p6 : Packet 3 := ⟨6,37,4612891272990,![2,3,37],![1,1,0],[(7,6),(13,6),(19,6)],[(5,1),(13,6),(17,6)]⟩
theorem closed6 : EmptyClass 7420738134810 4612891272990 :=
  (p6).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p7 : Packet 2 := ⟨7,37,6618496174290,![7,37],![1,0],[(13,7),(31,7)],[(5,2),(29,7)]⟩
theorem closed7 : EmptyClass 7420738134810 6618496174290 :=
  (p7).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p8 : Packet 2 := ⟨8,37,1203362940780,![2,37],![3,0],[(7,1),(19,8)],[(5,3),(17,8)]⟩
theorem closed8 : EmptyClass 7420738134810 1203362940780 :=
  (p8).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p9 : Packet 2 := ⟨9,37,3208967842080,![3,37],![2,0],[(7,2),(13,9)],[(5,4),(13,9)]⟩
theorem closed9 : EmptyClass 7420738134810 3208967842080 :=
  (p9).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p10 : Packet 3 := ⟨10,37,5214572743380,![2,5,37],![1,1,0],[(7,3),(13,10),(19,10)],[(13,10),(17,10),(29,10)]⟩
theorem closed10 : EmptyClass 7420738134810 5214572743380 :=
  (p10).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p11 : Packet 2 := ⟨11,37,7220177644680,![11,37],![1,0],[(7,4),(13,11)],[(5,1),(13,11)]⟩
theorem closed11 : EmptyClass 7420738134810 7220177644680 :=
  (p11).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p12 : Packet 3 := ⟨12,37,1805044411170,![2,3,37],![2,1,0],[(7,5),(13,12),(19,12)],[(5,2),(13,12),(17,12)]⟩
theorem closed12 : EmptyClass 7420738134810 1805044411170 :=
  (p12).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p13 : Packet 2 := ⟨13,37,3810649312470,![13,37],![1,0],[(7,6),(19,13)],[(5,3),(17,13)]⟩
theorem closed13 : EmptyClass 7420738134810 3810649312470 :=
  (p13).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p14 : Packet 3 := ⟨14,37,5816254213770,![2,7,37],![1,1,0],[(13,1),(19,14),(31,14)],[(5,4),(17,14),(29,14)]⟩
theorem closed14 : EmptyClass 7420738134810 5816254213770 :=
  (p14).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p15 : Packet 3 := ⟨15,37,401120980260,![3,5,37],![1,1,0],[(7,1),(13,2),(31,15)],[(13,2),(17,15),(29,15)]⟩
theorem closed15 : EmptyClass 7420738134810 401120980260 :=
  (p15).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p16 : Packet 2 := ⟨16,37,2406725881560,![2,37],![4,0],[(7,2),(19,16)],[(5,1),(17,16)]⟩
theorem closed16 : EmptyClass 7420738134810 2406725881560 :=
  (p16).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p17 : Packet 2 := ⟨17,37,4412330782860,![17,37],![1,0],[(7,3),(19,17)],[(5,2),(13,4)]⟩
theorem closed17 : EmptyClass 7420738134810 4412330782860 :=
  (p17).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p18 : Packet 3 := ⟨18,37,6417935684160,![2,3,37],![1,2,0],[(7,4),(13,5),(19,18)],[(5,3),(13,5),(17,1)]⟩
theorem closed18 : EmptyClass 7420738134810 6417935684160 :=
  (p18).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p19 : Packet 2 := ⟨19,37,1002802450650,![19,37],![1,0],[(7,5),(13,6)],[(5,4),(13,6)]⟩
theorem closed19 : EmptyClass 7420738134810 1002802450650 :=
  (p19).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p20 : Packet 3 := ⟨20,37,3008407351950,![2,5,37],![2,1,0],[(7,6),(13,7),(19,1)],[(13,7),(17,3),(29,20)]⟩
theorem closed20 : EmptyClass 7420738134810 3008407351950 :=
  (p20).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p21 : Packet 3 := ⟨21,37,5014012253250,![3,7,37],![1,1,0],[(13,8),(19,2),(31,21)],[(5,1),(13,8),(29,21)]⟩
theorem closed21 : EmptyClass 7420738134810 5014012253250 :=
  (p21).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p22 : Packet 3 := ⟨22,37,7019617154550,![2,11,37],![1,1,0],[(7,1),(13,9),(19,3)],[(5,2),(13,9),(17,5)]⟩
theorem closed22 : EmptyClass 7420738134810 7019617154550 :=
  (p22).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p23 : Packet 2 := ⟨23,37,1604483921040,![23,37],![1,0],[(7,2),(19,4)],[(5,3),(13,10)]⟩
theorem closed23 : EmptyClass 7420738134810 1604483921040 :=
  (p23).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p24 : Packet 3 := ⟨24,37,3610088822340,![2,3,37],![3,1,0],[(7,3),(13,11),(19,5)],[(5,4),(13,11),(17,7)]⟩
theorem closed24 : EmptyClass 7420738134810 3610088822340 :=
  (p24).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p25 : Packet 2 := ⟨25,37,5615693723640,![5,37],![2,0],[(7,4),(13,12)],[(13,12),(29,25)]⟩
theorem closed25 : EmptyClass 7420738134810 5615693723640 :=
  (p25).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p26 : Packet 3 := ⟨26,37,200560490130,![2,13,37],![1,1,0],[(7,5),(19,7),(31,26)],[(5,1),(17,9),(29,26)]⟩
theorem closed26 : EmptyClass 7420738134810 200560490130 :=
  (p26).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p27 : Packet 2 := ⟨27,37,2206165391430,![3,37],![3,0],[(7,6),(13,1)],[(5,2),(13,1)]⟩
theorem closed27 : EmptyClass 7420738134810 2206165391430 :=
  (p27).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p28 : Packet 3 := ⟨28,37,4211770292730,![2,7,37],![2,1,0],[(13,2),(19,9),(31,28)],[(5,3),(17,11),(29,28)]⟩
theorem closed28 : EmptyClass 7420738134810 4211770292730 :=
  (p28).close37 (by decide +kernel) (by decide) (by decide) (by decide)

private def p29 : Packet 2 := ⟨29,37,6217375194030,![29,37],![1,0],[(7,1),(13,3)],[(5,4),(17,12)]⟩
theorem closed29 : EmptyClass 7420738134810 6217375194030 :=
  (p29).close37 (by decide +kernel) (by decide) (by decide) (by decide)

end Erdos889.ShortPacket37
#print axioms Erdos889.ShortPacket37.closed29
