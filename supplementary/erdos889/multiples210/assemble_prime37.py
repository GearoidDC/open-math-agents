"""Assemble the complete set of missing-prime-37 residue classes."""

from emit_dual_tree_lean import FC


def write(module, lines):
    path = FC / (module + ".lean")
    content = "\n".join(lines) + "\n"
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_bytes(content.encode("utf-8"))


def assemble():
    primorial = 200560490130
    modulus = 37 * primorial
    residues = [(primorial * ((-k*pow(primorial,-1,37))%37)) for k in range(1,37)]
    values = "[" + ",".join(map(str,residues)) + "]"
    text = ["import E889MultiplesThirtyOne","import E889PackedRoot37","import E889PackedLate37"]
    text += ["","/-! Assembly of the residue classes at 37, with one explicit premise for offset 34. -/",
             "namespace Erdos889.Multiples","open ResidueBranches","set_option maxRecDepth 4000",
             f"theorem through37_of_34 (last : EmptyClass {modulus} {residues[33]})",
             f"    {{n : ℕ}} (big : 330<n) (sol : v_l 1 n=1) : {modulus}∣n := by",
             "  obtain ⟨w,hn⟩ := all_primes_through_31 big sol",
             "  let i : Fin 37 := ⟨w%37,Nat.mod_lt _ (by decide)⟩",
             f"  let R := {primorial}*i.val",
             f"  have res : Nat.ModEq {modulus} n R := by",
             f"    rw [hn]; exact (Nat.mod_modEq w 37).symm.mul_left' {primorial}",
             "  by_cases zero : i.val=0",
             "  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res",
             f"  have tab : ∀ j : Fin 37, j.val≠0 → {primorial}*j.val ∈ ({values} : List ℕ) := by decide +kernel",
             f"  have done : ∀ r ∈ ({values} : List ℕ), EmptyClass {modulus} r := by"]
    for k in range(1,37):
        proof = ("(automatic (k:=1) (p:=0) (q:=37) (by decide +kernel))" if k==1 else
                 "last" if k==34 else f"ShortPacket37.closed{k}" if k<30 else f"PackedLate37.K{k}.closed")
        text.append(f"    refine List.forall_mem_cons.mpr ⟨{proof},?_⟩")
    text.extend(["    simp","  exact (done R (tab i zero) big sol res).elim",
                 "end Erdos889.Multiples","#print axioms Erdos889.Multiples.through37_of_34"])
    write("E889Prime37Assembly", text)


if __name__ == "__main__":
    assemble()
