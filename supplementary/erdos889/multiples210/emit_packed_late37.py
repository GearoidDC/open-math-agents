"""Emit the six shorter branched certificates at 37 using the generic power panel."""
from emit_dual_tree_lean import FC,read_tree,tables
from emit_fast_shards import node_data
from emit_tree_shards import node_text
from emit_packed_root37 import rows,vector
from short_twelfth_tree import cut,characters
from survey_twelfth import target

def write():
    out=["import E889PackedTwelfth","import E889FastShard","",
         "/-! Six branched exclusions of offsets at the prime 37. -/",
         "namespace Erdos889.PackedLate37","open PowerResidues ResidueBranches",
         "set_option maxRecDepth 16000","set_option maxHeartbeats 0",""]
    for k in (30,31,32,33,35,36):
        ls,ns,paths=tables(read_tree(37,k))
        out.append(f"namespace K{k}")
        def visit(i):
            R,D=paths[i]
            hit=cut(R,D,37)
            if hit:
                d,q,bs,qs=hit
                assert d!=34
                rs=[rows(characters(qs,R,d,bs,m)[0]) for m in (3,4)]
                out.append(f"private def p{i} : Packet {len(bs)} := ⟨{d},{q},{R},{vector(bs)},{vector(target(d,bs))},{rs[0]},{rs[1]}⟩")
                out.append(f"private theorem closes{i} : EmptyClass {D} {R} := by")
                if d<=30:
                    out.append(f"  exact (p{i}).close37 (by decide +kernel) (by decide) (by decide) (by decide)")
                else:
                    out.extend(["  intro n big sol res",
                                f"  obtain ⟨z,shape⟩ := (p{i}).shape (by decide +kernel) res sol",
                                f"  exact TwelfthTree.gap (d:={d}) res big sol (by decide) (by decide +kernel) shape"])
            else:
                for a in ns[i][1]:
                    if a>0: visit(a-1)
                block=node_text(i,ls,ns,paths)
                first=next(j for j,s in enumerate(block) if s.startswith("theorem closes"))
                out.extend(node_data(i,ls,ns,paths))
                out.extend(s.replace("TreeShard.node_sound","FastShard.node_sound") for s in block[first:])
        visit(0)
        R,D=paths[0]
        out.extend([f"theorem closed : EmptyClass {D} {R} := @closes0",f"end K{k}",""])
    out+=["end Erdos889.PackedLate37","#print axioms Erdos889.PackedLate37.K36.closed",""]
    (FC/"E889PackedLate37.lean").write_bytes("\n".join(out).encode())

if __name__=="__main__":
    write()
