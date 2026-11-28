"""Emit Lean branching certificates with separately checked terminal classes as premises."""
from collections import defaultdict
import json
from math import prod
from pathlib import Path
from emit_dual_tree_lean import FC,PRIMES,crt_extend
from low_prime_lattice_bound import cap

HERE=Path(__file__).resolve().parent


def ident(k,path):
    return "k"+str(k)+"".join(f"_h{i}" for i in path)


def arr(values):
    return "#["+ ",".join(map(str,values))+"]"


def leaf_template(node):
    _,d,bs,c=node
    ws="["+",".join(f"({q},{w})" for q,w in c["weights"])+"]"
    base=c["base"] or 0
    H=c["scale"]
    return f"⟨{d},{bs[-1]},{ws},{H},{c['modulus']//H},{base},{cap(base) if base else 0}⟩"


def make_split(p,k,path,D,R,node):
    _,q,children=node
    templates=[]
    refs=[]
    auto=[]
    known=[]
    for h,child in enumerate(children):
        tag=child[0]
        auto.append(child[1] if tag=="auto" else 0)
        if tag=="auto": refs.append(0)
        elif tag=="dual":
            item="("+leaf_template(child)+",["+ ",".join(map(str,child[2]))+"])"
            if item not in templates: templates.append(item)
            refs.append(-templates.index(item)-1)
        else:
            refs.append(1)
            known.append((h,crt_extend(R,D,q,-h)[0]))
    name=ident(k,path)
    xs="["+",".join(str(t) for _,t in known)+"]"
    lines=[f"private def leaves_{name} : Array FastShard.Template := #[",",\n".join(templates)+"]",
           f"private def node_{name} : TreeVerifier.Node := ⟨{q},{arr(refs)},{arr(auto)}⟩",
           f"theorem {name}"]
    for h,t in known: lines.append(f"    (child{h} : EmptyClass {D*q} {t})")
    lines+= [f"    : EmptyClass {D} {R} := by",
             f"  apply FastShard.node_sound PreparedTables.trusted leaves_{name} node_{name} (known:={xs})"]
    if known:
        lines.append(f"  · change ∀ t ∈ {xs}, EmptyClass {D*q} t")
        for h,_ in known:
            lines.append(f"    refine List.forall_mem_cons.mpr ⟨child{h},?_⟩")
        lines.append("    simp")
    else: lines.append("  · simp")
    lines+=["  · decide +kernel",""]
    return lines


if __name__=="__main__":
    forest=json.loads((HERE/"primitive-forest.json").read_text())
    records=defaultdict(list)
    for p,k,root in forest:
        before=prod(q for q in PRIMES if q<p)
        R,D=crt_extend(0,before,p,-k)
        def visit(path,R,D,n):
            if n[0]!="split": return
            records[p].append((k,path,R,D,n))
            for h,child in enumerate(n[2]):
                if child[0]=="split": visit([*path,h],*crt_extend(R,D,n[1],-h),child)
        visit([],R,D,root)
    manifest=[]
    for p,nodes in records.items():
        ns=f"Erdos889.ForestSplit.P{p}"
        for start in range(0,len(nodes),5):
            name=f"E889ForestSplit{p}B{start//5}"
            lines=["import E889FastShard","import E889PreparedTables","",
                   f"/-! CRT splits for the first missing prime {p}. -/",f"namespace {ns}",
                   "open ResidueBranches","set_option maxHeartbeats 0","set_option maxRecDepth 16000",""]
            for k,path,R,D,node in nodes[start:start+5]:
                decl=ns+"."+ident(k,path)
                manifest.append(dict(p=p,k=k,path=path,module=name,decl=decl))
                lines.extend(make_split(p,k,path,D,R,node))
            lines.extend([f"end {ns}",f"#print axioms {decl}",""])
            (FC/(name+".lean")).write_bytes("\n".join(lines).encode())
    (HERE/"split-lean-manifest.json").write_text(json.dumps(manifest,separators=(",",":")))
    print(len(manifest),"splits;",sum(len(v) for p,v in records.items() if p>=41),"after the 37 reduction")
