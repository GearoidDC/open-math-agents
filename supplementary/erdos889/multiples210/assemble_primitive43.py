"""Assemble all 42 nonzero residues for a missing prime 43."""
from emit_packed_cyclo_prime import emit
from emit_cyclo_prime import assembly_lines
from emit_dual_tree_lean import FC

special=(34,39,42)
chunks=[]
for k in special:
    name=emit(43,k,k+1,True)
    text=(FC/(name+".lean")).read_text(encoding="utf-8").splitlines()
    chunks.extend(line for line in text if not line.startswith(("import ","/-!","#print axioms")))
out=["import E889CycloPacket","","/-! The three quadratic-character cases at 43. -/",*chunks,
     "#print axioms Erdos889.PackedCyclo.P43.closes42",""]
(FC/"E889ThreeAt43.lean").write_bytes("\n".join(out).encode())
ns="Erdos889.Mixed43"
out=["import E889ThreeAt43","import E889PrimitiveP43",""]
for line in assembly_lines(43,[],ns):
    for k in range(2,43):
        key=f"⟨closes{k},"
        ref=f"PackedCyclo.P43.closes{k}" if k in special else f"PrimitivePacket.P43.closes{k}"
        line=line.replace(key,f"⟨{ref},")
    out.append(line)
(FC/"E889Mixed43.lean").write_bytes("\n".join(out).encode())
