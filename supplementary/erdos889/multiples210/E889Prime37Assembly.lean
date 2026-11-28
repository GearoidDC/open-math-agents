import E889MultiplesThirtyOne
import E889PackedRoot37
import E889PackedLate37

/-! Assembly of the residue classes at 37, with one explicit premise for offset 34. -/
namespace Erdos889.Multiples
open ResidueBranches
set_option maxRecDepth 4000
theorem through37_of_34 (last : EmptyClass 7420738134810 1403923430910)
    {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 7420738134810∣n := by
  obtain ⟨w,hn⟩ := all_primes_through_31 big sol
  let i : Fin 37 := ⟨w%37,Nat.mod_lt _ (by decide)⟩
  let R := 200560490130*i.val
  have res : Nat.ModEq 7420738134810 n R := by
    rw [hn]; exact (Nat.mod_modEq w 37).symm.mul_left' 200560490130
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res
  have tab : ∀ j : Fin 37, j.val≠0 → 200560490130*j.val ∈ ([2005604901300,4011209802600,6016814703900,601681470390,2607286371690,4612891272990,6618496174290,1203362940780,3208967842080,5214572743380,7220177644680,1805044411170,3810649312470,5816254213770,401120980260,2406725881560,4412330782860,6417935684160,1002802450650,3008407351950,5014012253250,7019617154550,1604483921040,3610088822340,5615693723640,200560490130,2206165391430,4211770292730,6217375194030,802241960520,2807846861820,4813451763120,6819056664420,1403923430910,3409528332210,5415133233510] : List ℕ) := by decide +kernel
  have done : ∀ r ∈ ([2005604901300,4011209802600,6016814703900,601681470390,2607286371690,4612891272990,6618496174290,1203362940780,3208967842080,5214572743380,7220177644680,1805044411170,3810649312470,5816254213770,401120980260,2406725881560,4412330782860,6417935684160,1002802450650,3008407351950,5014012253250,7019617154550,1604483921040,3610088822340,5615693723640,200560490130,2206165391430,4211770292730,6217375194030,802241960520,2807846861820,4813451763120,6819056664420,1403923430910,3409528332210,5415133233510] : List ℕ), EmptyClass 7420738134810 r := by
    refine List.forall_mem_cons.mpr ⟨(automatic (k:=1) (p:=0) (q:=37) (by decide +kernel)),?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed2,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed3,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed4,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed5,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed6,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed7,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed8,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed9,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed10,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed11,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed12,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed13,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed14,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed15,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed16,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed17,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed18,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed19,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed20,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed21,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed22,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed23,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed24,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed25,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed26,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed27,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed28,?_⟩
    refine List.forall_mem_cons.mpr ⟨ShortPacket37.closed29,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K30.closed,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K31.closed,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K32.closed,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K33.closed,?_⟩
    refine List.forall_mem_cons.mpr ⟨last,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K35.closed,?_⟩
    refine List.forall_mem_cons.mpr ⟨PackedLate37.K36.closed,?_⟩
    simp
  exact (done R (tab i zero) big sol res).elim
end Erdos889.Multiples
#print axioms Erdos889.Multiples.through37_of_34
