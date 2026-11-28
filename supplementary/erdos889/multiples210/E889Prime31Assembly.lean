import E889SixthOffsets
import E889ResidueBranches

/-! Assemble the eight residual first offsets into divisibility by 31#. -/
namespace Erdos889.Multiples
open ResidueBranches

theorem through31_of_eight
    (h12 : EmptyClass 200560490130 6469693230)
    (h14 : EmptyClass 200560490130 174681717210)
    (h18 : EmptyClass 200560490130 109984784910)
    (h21 : EmptyClass 200560490130 161742330750)
    (h24 : EmptyClass 200560490130 12939386460)
    (h26 : EmptyClass 200560490130 181151410440)
    (h28 : EmptyClass 200560490130 148802944290)
    (h30 : EmptyClass 200560490130 116454478140)
    {n : ℕ} (big : 330<n) (sol : v_l 1 n=1) : 200560490130∣n := by
  obtain ⟨w,hn⟩ := all_primes_through_29 big sol
  let i : Fin 31 := ⟨w%31,Nat.mod_lt _ (by decide)⟩
  let R := 6469693230*i.val
  have res : Nat.ModEq 200560490130 n R := by
    rw [hn]
    exact (Nat.mod_modEq w 31).symm.mul_left' 6469693230
  by_cases zero : i.val=0
  · apply Nat.modEq_zero_iff_dvd.mp
    simpa only [R,zero,mul_zero] using res
  have table : ∀ j : Fin 31, j.val≠0 →
      let r := 6469693230*j.val
      let k := 31 - r%31
      0<k ∧ k<31 ∧ 31∣r+k ∧ (k ∈ ([12,14,18,21,24,26,28,30] : List ℕ) →
       r ∈ ([6469693230,174681717210,109984784910,161742330750,12939386460,181151410440,
            148802944290,116454478140] : List ℕ)) := by decide +kernel
  obtain ⟨pos,lt,hit,classes⟩ := table i zero
  let k := 31 - R%31
  have actual : 31∣n+k := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 31∣200560490130)).add_right k).trans (Nat.modEq_zero_iff_dvd.mpr hit))
  have mem := classes (SixthOffsets.remaining big sol pos lt actual)
  change R ∈ ([6469693230,174681717210,109984784910,161742330750,12939386460,181151410440,
    148802944290,116454478140] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e <;> rw [e] at res
  · exact (h12 big sol res).elim
  · exact (h14 big sol res).elim
  · exact (h18 big sol res).elim
  · exact (h21 big sol res).elim
  · exact (h24 big sol res).elim
  · exact (h26 big sol res).elim
  · exact (h28 big sol res).elim
  · exact (h30 big sol res).elim

end Erdos889.Multiples
#print axioms Erdos889.Multiples.through31_of_eight
