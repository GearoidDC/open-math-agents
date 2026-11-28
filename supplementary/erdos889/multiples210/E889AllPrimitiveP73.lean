import E889PrimitiveForestBatch06
import E889PrimitiveForestBatch07

/-! Excluding 73 as the least missing prime by its first residue. -/
namespace Erdos889.AllPrimitive.P73
open ResidueBranches
set_option maxRecDepth 8000

private theorem closes1 : EmptyClass 40729680599249024150621323470 7253230791647086492576400070 := by
  intro n big sol res
  have h : 73∣n+1 := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 73∣40729680599249024150621323470)).add_right 1).trans (by decide))
  have le := SmallOffsets.successor_divisor_large big sol (by decide : Nat.Prime 73) h
  omega

theorem divide {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) (prior : 557940830126698960967415390∣n) : 40729680599249024150621323470∣n := by
  obtain ⟨w,hn⟩ := prior
  let i : Fin 73 := ⟨w%73,Nat.mod_lt _ (by decide)⟩
  let R := 557940830126698960967415390*i.val
  have res : Nat.ModEq 40729680599249024150621323470 n R := by
    rw [hn]; exact (Nat.mod_modEq w 73).symm.mul_left' 557940830126698960967415390
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res
  have tab : ∀ t : Fin 73, t.val≠0 → 557940830126698960967415390*t.val∈([7253230791647086492576400070,14506461583294172985152800140,21759692374941259477729200210,29012923166588345970305600280,36266153958235432462882000350,2789704150633494804837076950,10042934942280581297413477020,17296165733927667789989877090,24549396525574754282566277160,31802627317221840775142677230,39055858108868927267719077300,5579408301266989609674153900,12832639092914076102250553970,20085869884561162594826954040,27339100676208249087403354110,34592331467855335579979754180,1115881660253397921934830780,8369112451900484414511230850,15622343243547570907087630920,22875574035194657399664030990,30128804826841743892240431060,37382035618488830384816831130,3905585810886892726771907730,11158816602533979219348307800,18412047394181065711924707870,25665278185828152204501107940,32918508977475238697077508010,40171739769122325189653908080,6695289961520387531608984680,13948520753167474024185384750,21201751544814560516761784820,28454982336461647009338184890,35708213128108733501914584960,2231763320506795843869661560,9484994112153882336446061630,16738224903800968829022461700,23991455695448055321598861770,31244686487095141814175261840,38497917278742228306751661910,5021467471140290648706738510,12274698262787377141283138580,19527929054434463633859538650,26781159846081550126435938720,34034390637728636619012338790,557940830126698960967415390,7811171621773785453543815460,15064402413420871946120215530,22317633205067958438696615600,29570863996715044931273015670,36824094788362131423849415740,3347644980760193765804492340,10600875772407280258380892410,17854106564054366750957292480,25107337355701453243533692550,32360568147348539736110092620,39613798938995626228686492690,6137349131393688570641569290,13390579923040775063217969360,20643810714687861555794369430,27897041506334948048370769500,35150272297982034540947169570,1673822490380096882902246170,8927053282027183375478646240,16180284073674269868055046310,23433514865321356360631446380,30686745656968442853207846450,37939976448615529345784246520,4463526641013591687739323120,11716757432660678180315723190,18969988224307764672892123260,26223219015954851165468523330,33476449807601937658044923400] : List ℕ) := by decide +kernel
  have done : ∀ r ∈ ([7253230791647086492576400070,14506461583294172985152800140,21759692374941259477729200210,29012923166588345970305600280,36266153958235432462882000350,2789704150633494804837076950,10042934942280581297413477020,17296165733927667789989877090,24549396525574754282566277160,31802627317221840775142677230,39055858108868927267719077300,5579408301266989609674153900,12832639092914076102250553970,20085869884561162594826954040,27339100676208249087403354110,34592331467855335579979754180,1115881660253397921934830780,8369112451900484414511230850,15622343243547570907087630920,22875574035194657399664030990,30128804826841743892240431060,37382035618488830384816831130,3905585810886892726771907730,11158816602533979219348307800,18412047394181065711924707870,25665278185828152204501107940,32918508977475238697077508010,40171739769122325189653908080,6695289961520387531608984680,13948520753167474024185384750,21201751544814560516761784820,28454982336461647009338184890,35708213128108733501914584960,2231763320506795843869661560,9484994112153882336446061630,16738224903800968829022461700,23991455695448055321598861770,31244686487095141814175261840,38497917278742228306751661910,5021467471140290648706738510,12274698262787377141283138580,19527929054434463633859538650,26781159846081550126435938720,34034390637728636619012338790,557940830126698960967415390,7811171621773785453543815460,15064402413420871946120215530,22317633205067958438696615600,29570863996715044931273015670,36824094788362131423849415740,3347644980760193765804492340,10600875772407280258380892410,17854106564054366750957292480,25107337355701453243533692550,32360568147348539736110092620,39613798938995626228686492690,6137349131393688570641569290,13390579923040775063217969360,20643810714687861555794369430,27897041506334948048370769500,35150272297982034540947169570,1673822490380096882902246170,8927053282027183375478646240,16180284073674269868055046310,23433514865321356360631446380,30686745656968442853207846450,37939976448615529345784246520,4463526641013591687739323120,11716757432660678180315723190,18969988224307764672892123260,26223219015954851165468523330,33476449807601937658044923400] : List ℕ), EmptyClass 40729680599249024150621323470 r := by
    refine List.forall_mem_cons.mpr ⟨closes1,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k2,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k3,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k4,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k5,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k6,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k7,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k8,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k9,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k10,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k11,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k12,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k13,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k14,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k15,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k16,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k17,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k18,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k19,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k20,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k21,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k22,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k23,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k24,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k25,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k26,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k27,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k28,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k29,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k30,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k31,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k32,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k33,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k34,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k35,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k36,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k37,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k38,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k39,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k40,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k41,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k42,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k43,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k44,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k45,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k46,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k47,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k48,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k49,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k50,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k51,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k52,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k53,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k54,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k55,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k56,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k57,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k58,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k59,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k60,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k61,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k62,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k63,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k64,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k65,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k66,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k67,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k68,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k69,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k70,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k71,?_⟩
    refine List.forall_mem_cons.mpr ⟨Erdos889.PrimitiveForest.P73.k72,?_⟩
    simp
  exact (done R (tab i zero) big sol res).elim

theorem force {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<73 → q∣n) : 73∣n := by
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
  have dv19 : 7858321551080267055879090∣n :=
    (by decide : Nat.Coprime 117288381359406970983270 67).mul_dvd_of_dvd_of_dvd dv18 (prior 67 (by decide) (by decide))
  have dv20 : 557940830126698960967415390∣n :=
    (by decide : Nat.Coprime 7858321551080267055879090 71).mul_dvd_of_dvd_of_dvd dv19 (prior 71 (by decide) (by decide))
  exact (by decide : 73∣40729680599249024150621323470).trans (divide big sol dv20)

end Erdos889.AllPrimitive.P73
#print axioms Erdos889.AllPrimitive.P73.divide
#print axioms Erdos889.AllPrimitive.P73.force
