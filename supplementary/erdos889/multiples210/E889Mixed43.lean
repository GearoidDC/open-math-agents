import E889ThreeAt43
import E889PrimitiveP43


/-! Excluding 43 as the least missing prime by its first residue. -/
namespace Erdos889.Mixed43
open ResidueBranches
set_option maxRecDepth 8000

private theorem closes1 : EmptyClass 13082761331670030 11561510014033980 := by
  intro n big sol res
  have h : 43∣n+1 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 43∣13082761331670030)).add_right 1).trans (by decide))
  have le := SmallOffsets.successor_divisor_large big sol (by decide : Nat.Prime 43) h
  omega

theorem divide {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (prior : 304250263527210∣n) : 13082761331670030∣n := by
  obtain ⟨w,hn⟩ := prior
  let i : Fin 43 := ⟨w%43,Nat.mod_lt _ (by decide)⟩
  let R := 304250263527210*i.val
  have res : Nat.ModEq 13082761331670030 n R := by
    rw [hn]; exact (Nat.mod_modEq w 43).symm.mul_left' 304250263527210
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res
  have tab : ∀ t : Fin 43, t.val≠0 → 304250263527210*t.val∈([11561510014033980,10040258696397930,8519007378761880,6997756061125830,5476504743489780,3955253425853730,2434002108217680,912750790581630,12474260804615610,10953009486979560,9431758169343510,7910506851707460,6389255534071410,4868004216435360,3346752898799310,1825501581163260,304250263527210,11865760277561190,10344508959925140,8823257642289090,7302006324653040,5780755007016990,4259503689380940,2738252371744890,1217001054108840,12778511068142820,11257259750506770,9736008432870720,8214757115234670,6693505797598620,5172254479962570,3651003162326520,2129751844690470,608500527054420,12170010541088400,10648759223452350,9127507905816300,7606256588180250,6085005270544200,4563753952908150,3042502635272100,1521251317636050] : List ℕ) := by decide +kernel
  have done : ∀ r ∈ ([11561510014033980,10040258696397930,8519007378761880,6997756061125830,5476504743489780,3955253425853730,2434002108217680,912750790581630,12474260804615610,10953009486979560,9431758169343510,7910506851707460,6389255534071410,4868004216435360,3346752898799310,1825501581163260,304250263527210,11865760277561190,10344508959925140,8823257642289090,7302006324653040,5780755007016990,4259503689380940,2738252371744890,1217001054108840,12778511068142820,11257259750506770,9736008432870720,8214757115234670,6693505797598620,5172254479962570,3651003162326520,2129751844690470,608500527054420,12170010541088400,10648759223452350,9127507905816300,7606256588180250,6085005270544200,4563753952908150,3042502635272100,1521251317636050] : List ℕ), EmptyClass 13082761331670030 r := by
    refine List.forall_mem_cons.mpr ⟨closes1,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes2,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes3,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes4,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes5,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes6,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes7,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes8,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes9,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes10,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes11,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes12,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes13,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes14,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes15,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes16,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes17,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes18,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes19,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes20,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes21,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes22,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes23,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes24,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes25,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes26,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes27,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes28,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes29,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes30,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes31,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes32,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes33,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedCyclo.P43.closes34,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes35,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes36,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes37,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes38,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedCyclo.P43.closes39,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes40,?_⟩
    refine List.forall_mem_cons.mpr ⟨PrimitivePacket.P43.closes41,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedCyclo.P43.closes42,?_⟩
    simp
  exact (done R (tab i zero) big sol res).elim

theorem force {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<43 → q∣n) : 43∣n := by
  have dv0 : 1∣n := one_dvd _
  have dv1 : 2∣n :=
    (by decide : Nat.Coprime 1 2).mul_dvd_of_dvd_of_dvd dv0 (prior 2 (by decide) (by decide))
  have dv2 : 6∣n :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd dv1 (prior 3 (by decide) (by decide))
  have dv3 : 30∣n :=
    (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd dv2 (prior 5 (by decide) (by decide))
  have dv4 : 210∣n :=
    (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd dv3 (prior 7 (by decide) (by decide))
  have dv5 : 2310∣n :=
    (by decide : Nat.Coprime 210 11).mul_dvd_of_dvd_of_dvd dv4 (prior 11 (by decide) (by decide))
  have dv6 : 30030∣n :=
    (by decide : Nat.Coprime 2310 13).mul_dvd_of_dvd_of_dvd dv5 (prior 13 (by decide) (by decide))
  have dv7 : 510510∣n :=
    (by decide : Nat.Coprime 30030 17).mul_dvd_of_dvd_of_dvd dv6 (prior 17 (by decide) (by decide))
  have dv8 : 9699690∣n :=
    (by decide : Nat.Coprime 510510 19).mul_dvd_of_dvd_of_dvd dv7 (prior 19 (by decide) (by decide))
  have dv9 : 223092870∣n :=
    (by decide : Nat.Coprime 9699690 23).mul_dvd_of_dvd_of_dvd dv8 (prior 23 (by decide) (by decide))
  have dv10 : 6469693230∣n :=
    (by decide : Nat.Coprime 223092870 29).mul_dvd_of_dvd_of_dvd dv9 (prior 29 (by decide) (by decide))
  have dv11 : 200560490130∣n :=
    (by decide : Nat.Coprime 6469693230 31).mul_dvd_of_dvd_of_dvd dv10 (prior 31 (by decide) (by decide))
  have dv12 : 7420738134810∣n :=
    (by decide : Nat.Coprime 200560490130 37).mul_dvd_of_dvd_of_dvd dv11 (prior 37 (by decide) (by decide))
  have dv13 : 304250263527210∣n :=
    (by decide : Nat.Coprime 7420738134810 41).mul_dvd_of_dvd_of_dvd dv12 (prior 41 (by decide) (by decide))
  exact (by decide : 43∣13082761331670030).trans (divide big sol dv13)

end Erdos889.Mixed43
#print axioms Erdos889.Mixed43.divide
#print axioms Erdos889.Mixed43.force
