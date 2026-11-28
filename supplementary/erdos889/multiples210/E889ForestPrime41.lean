import E889ForestOther41B0
import E889ForestOther41B1
import E889ForestSplit41B0
import E889ForestSplit41B1
import E889ForestSplit41B2
import E889ForestSplit41B3
import E889ForestSplit41B4
import E889ForestSplit41B5
import E889ForestSplit41B6
import E889PrimitiveForestBatch01
import E889PrimitiveForestBatch02

/-! Excluding 41 as the least missing prime by its first residue. -/
namespace Erdos889.Forest.P41
open ResidueBranches
set_option maxRecDepth 8000

private theorem closes2 : EmptyClass 304250263527210 200359929639870 := Erdos889.PrimitiveForest.P41.k2
private theorem closes3 : EmptyClass 304250263527210 148414762696200 := Erdos889.PrimitiveForest.P41.k3
private theorem closes4 : EmptyClass 304250263527210 96469595752530 := Erdos889.PrimitiveForest.P41.k4
private theorem closes5 : EmptyClass 304250263527210 44524428808860 := Erdos889.PrimitiveForest.P41.k5
private theorem closes6 : EmptyClass 304250263527210 296829525392400 := Erdos889.PrimitiveForest.P41.k6
private theorem closes7 : EmptyClass 304250263527210 244884358448730 := Erdos889.PrimitiveForest.P41.k7
private theorem closes8 : EmptyClass 304250263527210 192939191505060 := Erdos889.PrimitiveForest.P41.k8
private theorem closes9 : EmptyClass 304250263527210 140994024561390 := Erdos889.PrimitiveForest.P41.k9
private theorem closes10 : EmptyClass 304250263527210 89048857617720 := Erdos889.PrimitiveForest.P41.k10
private theorem closes11 : EmptyClass 304250263527210 37103690674050 := Erdos889.PrimitiveForest.P41.k11
private theorem closes12 : EmptyClass 304250263527210 289408787257590 := Erdos889.PrimitiveForest.P41.k12
private theorem closes13 : EmptyClass 304250263527210 237463620313920 := Erdos889.PrimitiveForest.P41.k13
private theorem closes14 : EmptyClass 304250263527210 185518453370250 := Erdos889.PrimitiveForest.P41.k14
private theorem closes15 : EmptyClass 304250263527210 133573286426580 := Erdos889.PrimitiveForest.P41.k15
private theorem closes16 : EmptyClass 304250263527210 81628119482910 := Erdos889.PrimitiveForest.P41.k16
private theorem closes17 : EmptyClass 304250263527210 29682952539240 := Erdos889.PrimitiveForest.P41.k17
private theorem closes18 : EmptyClass 304250263527210 281988049122780 := Erdos889.PrimitiveForest.P41.k18
private theorem closes19 : EmptyClass 304250263527210 230042882179110 := Erdos889.PrimitiveForest.P41.k19
private theorem closes20 : EmptyClass 304250263527210 178097715235440 := Erdos889.PrimitiveForest.P41.k20
private theorem closes21 : EmptyClass 304250263527210 126152548291770 := Erdos889.PrimitiveForest.P41.k21
private theorem closes22 : EmptyClass 304250263527210 74207381348100 := Erdos889.PrimitiveForest.P41.k22
private theorem closes23 : EmptyClass 304250263527210 22262214404430 := Erdos889.PrimitiveForest.P41.k23
private theorem closes24 : EmptyClass 304250263527210 274567310987970 := Erdos889.PrimitiveForest.P41.k24
private theorem closes25 : EmptyClass 304250263527210 222622144044300 := Erdos889.PrimitiveForest.P41.k25
private theorem closes26 : EmptyClass 304250263527210 170676977100630 := Erdos889.PrimitiveForest.P41.k26
private theorem closes27 : EmptyClass 304250263527210 118731810156960 := Erdos889.PrimitiveForest.P41.k27
private theorem closes28 : EmptyClass 304250263527210 66786643213290 := Erdos889.PrimitiveForest.P41.k28
private theorem closes29 : EmptyClass 304250263527210 14841476269620 := Erdos889.PrimitiveForest.P41.k29
private theorem closes30 : EmptyClass 304250263527210 267146572853160 := (Erdos889.ForestSplit.P41.k30 (Erdos889.ForestSplit.P41.k30_h0 (Erdos889.ForestSplit.P41.k30_h0_h0 Erdos889.PrimitiveForest.P41.k30_h0_h0_h0 Erdos889.PrimitiveForest.P41.k30_h0_h0_h9) Erdos889.PrimitiveForest.P41.k30_h0_h15 Erdos889.PrimitiveForest.P41.k30_h0_h31 Erdos889.ForestOther.P41.k30_h0_h39))
private theorem closes31 : EmptyClass 304250263527210 215201405909490 := Erdos889.PrimitiveForest.P41.k31
private theorem closes32 : EmptyClass 304250263527210 163256238965820 := Erdos889.PrimitiveForest.P41.k32
private theorem closes33 : EmptyClass 304250263527210 111311072022150 := (Erdos889.ForestSplit.P41.k33 (Erdos889.ForestSplit.P41.k33_h0 (Erdos889.ForestSplit.P41.k33_h0_h0 Erdos889.PrimitiveForest.P41.k33_h0_h0_h0 Erdos889.PrimitiveForest.P41.k33_h0_h0_h3 Erdos889.PrimitiveForest.P41.k33_h0_h0_h6 Erdos889.PrimitiveForest.P41.k33_h0_h0_h14 (Erdos889.ForestSplit.P41.k33_h0_h0_h30 (Erdos889.ForestSplit.P41.k33_h0_h0_h30_h0)) Erdos889.ForestOther.P41.k33_h0_h0_h51) Erdos889.PrimitiveForest.P41.k33_h0_h3 Erdos889.PrimitiveForest.P41.k33_h0_h14 Erdos889.PrimitiveForest.P41.k33_h0_h37) Erdos889.PrimitiveForest.P41.k33_h30)
private theorem closes34 : EmptyClass 304250263527210 59365905078480 := (Erdos889.ForestSplit.P41.k34 (Erdos889.ForestSplit.P41.k34_h0 (Erdos889.ForestSplit.P41.k34_h0_h0 (Erdos889.ForestSplit.P41.k34_h0_h0_h0 (Erdos889.ForestSplit.P41.k34_h0_h0_h0_h0 (Erdos889.ForestSplit.P41.k34_h0_h0_h0_h0_h0 (Erdos889.ForestSplit.P41.k34_h0_h0_h0_h0_h0_h0 Erdos889.PrimitiveForest.P41.k34_h0_h0_h0_h0_h0_h0_h0 Erdos889.PrimitiveForest.P41.k34_h0_h0_h0_h0_h0_h0_h17) Erdos889.ForestOther.P41.k34_h0_h0_h0_h0_h0_h60)) Erdos889.ForestOther.P41.k34_h0_h0_h0_h39 Erdos889.ForestOther.P41.k34_h0_h0_h0_h56) Erdos889.ForestOther.P41.k34_h0_h0_h36) Erdos889.ForestOther.P41.k34_h0_h17 Erdos889.PrimitiveForest.P41.k34_h0_h18 Erdos889.ForestOther.P41.k34_h0_h39))
private theorem closes35 : EmptyClass 304250263527210 7420738134810 := Erdos889.PrimitiveForest.P41.k35
private theorem closes36 : EmptyClass 304250263527210 259725834718350 := Erdos889.PrimitiveForest.P41.k36
private theorem closes37 : EmptyClass 304250263527210 207780667774680 := Erdos889.PrimitiveForest.P41.k37
private theorem closes38 : EmptyClass 304250263527210 155835500831010 := (Erdos889.ForestSplit.P41.k38 (Erdos889.ForestSplit.P41.k38_h0 (Erdos889.ForestSplit.P41.k38_h0_h0 (Erdos889.ForestSplit.P41.k38_h0_h0_h0 (Erdos889.ForestSplit.P41.k38_h0_h0_h0_h0 Erdos889.PrimitiveForest.P41.k38_h0_h0_h0_h0_h0) Erdos889.ForestOther.P41.k38_h0_h0_h0_h14 Erdos889.ForestOther.P41.k38_h0_h0_h0_h55)) Erdos889.ForestOther.P41.k38_h0_h19 Erdos889.ForestOther.P41.k38_h0_h33 Erdos889.ForestOther.P41.k38_h0_h42 Erdos889.ForestOther.P41.k38_h0_h46) Erdos889.PrimitiveForest.P41.k38_h14)
private theorem closes39 : EmptyClass 304250263527210 103890333887340 := (Erdos889.ForestSplit.P41.k39 (Erdos889.ForestSplit.P41.k39_h0 (Erdos889.ForestSplit.P41.k39_h0_h0 (Erdos889.ForestSplit.P41.k39_h0_h0_h0 (Erdos889.ForestSplit.P41.k39_h0_h0_h0_h0 Erdos889.PrimitiveForest.P41.k39_h0_h0_h0_h0_h0) Erdos889.PrimitiveForest.P41.k39_h0_h0_h0_h15 Erdos889.ForestOther.P41.k39_h0_h0_h0_h58)) Erdos889.ForestOther.P41.k39_h0_h24 Erdos889.PrimitiveForest.P41.k39_h0_h28 (Erdos889.ForestSplit.P41.k39_h0_h40 (Erdos889.ForestSplit.P41.k39_h0_h40_h0 (Erdos889.ForestSplit.P41.k39_h0_h40_h0_h0 Erdos889.PrimitiveForest.P41.k39_h0_h40_h0_h0_h0)))))
private theorem closes40 : EmptyClass 304250263527210 51945166943670 := (Erdos889.ForestSplit.P41.k40 (Erdos889.ForestSplit.P41.k40_h0 (Erdos889.ForestSplit.P41.k40_h0_h0 (Erdos889.ForestSplit.P41.k40_h0_h0_h0 (Erdos889.ForestSplit.P41.k40_h0_h0_h0_h0 Erdos889.PrimitiveForest.P41.k40_h0_h0_h0_h0_h0) Erdos889.PrimitiveForest.P41.k40_h0_h0_h0_h26 Erdos889.ForestOther.P41.k40_h0_h0_h0_h52 Erdos889.ForestOther.P41.k40_h0_h0_h0_h55) Erdos889.ForestOther.P41.k40_h0_h0_h29) Erdos889.ForestOther.P41.k40_h0_h14 Erdos889.ForestOther.P41.k40_h0_h20 Erdos889.PrimitiveForest.P41.k40_h0_h29))

private theorem closes1 : EmptyClass 304250263527210 252305096583540 := by
  intro n big sol res
  have h : 41∣n+1 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 41∣304250263527210)).add_right 1).trans (by decide))
  have le := SmallOffsets.successor_divisor_large big sol (by decide : Nat.Prime 41) h
  omega

theorem divide {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (prior : 7420738134810∣n) : 304250263527210∣n := by
  obtain ⟨w,hn⟩ := prior
  let i : Fin 41 := ⟨w%41,Nat.mod_lt _ (by decide)⟩
  let R := 7420738134810*i.val
  have res : Nat.ModEq 304250263527210 n R := by
    rw [hn]; exact (Nat.mod_modEq w 41).symm.mul_left' 7420738134810
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res
  have tab : ∀ t : Fin 41, t.val≠0 → 7420738134810*t.val∈([252305096583540,200359929639870,148414762696200,96469595752530,44524428808860,296829525392400,244884358448730,192939191505060,140994024561390,89048857617720,37103690674050,289408787257590,237463620313920,185518453370250,133573286426580,81628119482910,29682952539240,281988049122780,230042882179110,178097715235440,126152548291770,74207381348100,22262214404430,274567310987970,222622144044300,170676977100630,118731810156960,66786643213290,14841476269620,267146572853160,215201405909490,163256238965820,111311072022150,59365905078480,7420738134810,259725834718350,207780667774680,155835500831010,103890333887340,51945166943670] : List ℕ) := by decide +kernel
  have done : ∀ r ∈ ([252305096583540,200359929639870,148414762696200,96469595752530,44524428808860,296829525392400,244884358448730,192939191505060,140994024561390,89048857617720,37103690674050,289408787257590,237463620313920,185518453370250,133573286426580,81628119482910,29682952539240,281988049122780,230042882179110,178097715235440,126152548291770,74207381348100,22262214404430,274567310987970,222622144044300,170676977100630,118731810156960,66786643213290,14841476269620,267146572853160,215201405909490,163256238965820,111311072022150,59365905078480,7420738134810,259725834718350,207780667774680,155835500831010,103890333887340,51945166943670] : List ℕ), EmptyClass 304250263527210 r := by
    refine List.forall_mem_cons.mpr ⟨closes1,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes2,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes3,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes4,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes5,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes6,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes7,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes8,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes9,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes10,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes11,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes12,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes13,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes14,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes15,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes16,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes17,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes18,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes19,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes20,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes21,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes22,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes23,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes24,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes25,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes26,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes27,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes28,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes29,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes30,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes31,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes32,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes33,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes34,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes35,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes36,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes37,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes38,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes39,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes40,?_⟩
    simp
  exact (done R (tab i zero) big sol res).elim

theorem force {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<41 → q∣n) : 41∣n := by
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
  exact (by decide : 41∣304250263527210).trans (divide big sol dv12)

end Erdos889.Forest.P41
#print axioms Erdos889.Forest.P41.divide
#print axioms Erdos889.Forest.P41.force
