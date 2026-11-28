import E889PackedCycloP67From2
import E889PackedCycloP67From26
import E889PackedCycloP67From50

/-! Excluding 67 as the least missing prime by its first residue. -/
namespace Erdos889.PackedCyclo.P67
open ResidueBranches
set_option maxRecDepth 8000

private theorem closes1 : EmptyClass 7858321551080267055879090 3401363059422802158514830 := by
  intro n big sol res
  have h : 67∣n+1 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 67∣7858321551080267055879090)).add_right 1).trans (by decide))
  have le := SmallOffsets.successor_divisor_large big sol (by decide : Nat.Prime 67) h
  omega

theorem divide {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (prior : 117288381359406970983270∣n) : 7858321551080267055879090∣n := by
  obtain ⟨w,hn⟩ := prior
  let i : Fin 67 := ⟨w%67,Nat.mod_lt _ (by decide)⟩
  let R := 117288381359406970983270*i.val
  have res : Nat.ModEq 7858321551080267055879090 n R := by
    rw [hn]; exact (Nat.mod_modEq w 67).symm.mul_left' 117288381359406970983270
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res
  have tab : ∀ t : Fin 67, t.val≠0 → 117288381359406970983270*t.val∈([3401363059422802158514830,6802726118845604317029660,2345767627188139419665400,5747130686610941578180230,1290172194953476680815970,4691535254376278839330800,234576762718813941966540,3635939822141616100481370,7037302881564418258996200,2580344389906953361631940,5981707449329755520146770,1524748957672290622782510,4926112017095092781297340,469153525437627883933080,3870516584860430042447910,7271879644283232200962740,2814921152625767303598480,6216284212048569462113310,1759325720391104564749050,5160688779813906723263880,703730288156441825899620,4105093347579243984414450,7506456407002046142929280,3049497915344581245565020,6450860974767383404079850,1993902483109918506715590,5395265542532720665230420,938307050875255767866160,4339670110298057926380990,7741033169720860084895820,3284074678063395187531560,6685437737486197346046390,2228479245828732448682130,5629842305251534607196960,1172883813594069709832700,4574246873016871868347530,117288381359406970983270,3518651440782209129498100,6920014500205011288012930,2463056008547546390648670,5864419067970348549163500,1407460576312883651799240,4808823635735685810314070,351865144078220912949810,3753228203501023071464640,7154591262923825229979470,2697632771266360332615210,6098995830689162491130040,1642037339031697593765780,5043400398454499752280610,586441906797034854916350,3987804966219837013431180,7389168025642639171946010,2932209533985174274581750,6333572593407976433096580,1876614101750511535732320,5277977161173313694247150,821018669515848796882890,4222381728938650955397720,7623744788361453113912550,3166786296703988216548290,6568149356126790375063120,2111190864469325477698860,5512553923892127636213690,1055595432234662738849430,4456958491657464897364260] : List ℕ) := by decide +kernel
  have done : ∀ r ∈ ([3401363059422802158514830,6802726118845604317029660,2345767627188139419665400,5747130686610941578180230,1290172194953476680815970,4691535254376278839330800,234576762718813941966540,3635939822141616100481370,7037302881564418258996200,2580344389906953361631940,5981707449329755520146770,1524748957672290622782510,4926112017095092781297340,469153525437627883933080,3870516584860430042447910,7271879644283232200962740,2814921152625767303598480,6216284212048569462113310,1759325720391104564749050,5160688779813906723263880,703730288156441825899620,4105093347579243984414450,7506456407002046142929280,3049497915344581245565020,6450860974767383404079850,1993902483109918506715590,5395265542532720665230420,938307050875255767866160,4339670110298057926380990,7741033169720860084895820,3284074678063395187531560,6685437737486197346046390,2228479245828732448682130,5629842305251534607196960,1172883813594069709832700,4574246873016871868347530,117288381359406970983270,3518651440782209129498100,6920014500205011288012930,2463056008547546390648670,5864419067970348549163500,1407460576312883651799240,4808823635735685810314070,351865144078220912949810,3753228203501023071464640,7154591262923825229979470,2697632771266360332615210,6098995830689162491130040,1642037339031697593765780,5043400398454499752280610,586441906797034854916350,3987804966219837013431180,7389168025642639171946010,2932209533985174274581750,6333572593407976433096580,1876614101750511535732320,5277977161173313694247150,821018669515848796882890,4222381728938650955397720,7623744788361453113912550,3166786296703988216548290,6568149356126790375063120,2111190864469325477698860,5512553923892127636213690,1055595432234662738849430,4456958491657464897364260] : List ℕ), EmptyClass 7858321551080267055879090 r := by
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
    refine List.forall_mem_cons.mpr ⟨closes41,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes42,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes43,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes44,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes45,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes46,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes47,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes48,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes49,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes50,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes51,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes52,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes53,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes54,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes55,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes56,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes57,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes58,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes59,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes60,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes61,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes62,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes63,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes64,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes65,?_⟩
    refine List.forall_mem_cons.mpr ⟨closes66,?_⟩
    simp
  exact (done R (tab i zero) big sol res).elim

theorem force {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<67 → q∣n) : 67∣n := by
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
  have dv14 : 13082761331670030∣n :=
    (by decide : Nat.Coprime 304250263527210 43).mul_dvd_of_dvd_of_dvd dv13 (prior 43 (by decide) (by decide))
  have dv15 : 614889782588491410∣n :=
    (by decide : Nat.Coprime 13082761331670030 47).mul_dvd_of_dvd_of_dvd dv14 (prior 47 (by decide) (by decide))
  have dv16 : 32589158477190044730∣n :=
    (by decide : Nat.Coprime 614889782588491410 53).mul_dvd_of_dvd_of_dvd dv15 (prior 53 (by decide) (by decide))
  have dv17 : 1922760350154212639070∣n :=
    (by decide : Nat.Coprime 32589158477190044730 59).mul_dvd_of_dvd_of_dvd dv16 (prior 59 (by decide) (by decide))
  have dv18 : 117288381359406970983270∣n :=
    (by decide : Nat.Coprime 1922760350154212639070 61).mul_dvd_of_dvd_of_dvd dv17 (prior 61 (by decide) (by decide))
  exact (by decide : 67∣7858321551080267055879090).trans (divide big sol dv18)

end Erdos889.PackedCyclo.P67
#print axioms Erdos889.PackedCyclo.P67.divide
#print axioms Erdos889.PackedCyclo.P67.force
