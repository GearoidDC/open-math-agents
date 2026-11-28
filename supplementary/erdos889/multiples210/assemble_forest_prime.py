"""Connect terminal power certificates, modular contradictions and all CRT refinements at one prime."""
import argparse
import json
from math import prod
from pathlib import Path
from dual_certificates import dual_certificate,verify
from dataclasses import asdict
from emit_cyclo_prime import assembly_lines
from emit_dual_tree_lean import FC,PRIMES,crt_extend
from emit_forest_splits import ident,leaf_template
from low_prime_lattice_bound import cap

HERE=Path(__file__).resolve().parent


def emit(p):
    assert p>=41 and p in PRIMES
    def refs(file):
        return {(e["k"],tuple(e["path"])):e for e in json.loads((HERE/file).read_text()) if e["p"]==p}
    prim=refs("primitive-lean-manifest.json")
    splits=refs("split-lean-manifest.json")
    forest={k:v for q,k,v in json.loads((HERE/"primitive-forest.json").read_text()) if q==p}
    qs=PRIMES[:PRIMES.index(p)+1]
    old=prod(qs[:-1])
    deps=set()
    others=[]
    roots=[]
    ns=f"Erdos889.Forest.P{p}"
    def term(k,path,R,D,node):
        ix=k,tuple(path)
        t=node[0]
        if t in ("primitive","split"):
            row=(prim if t=="primitive" else splits)[ix]
            deps.add(row["module"])
            name=row["decl"]
            if t=="primitive": return name
            args=[]
            for h,child in enumerate(node[2]):
                if child[0] not in ("auto","dual"):
                    args.append(term(k,[*path,h],*crt_extend(R,D,node[1],-h),child))
            return "("+name+(" "+" ".join(args) if args else "")+")"
        if t=="dual":
            assert not path
            statements=[f"  exact TreeVerifier.leaf_sound PreparedTables.trusted {leaf_template(node)} (by decide +kernel)"]
        else:
            assert t=="character", (p,k,path,t)
            _,d,bs,ws,a,b=node
            entries=[]
            for x,(h,rows) in zip(bs,ws):
                entries.append(f"({x},⟨{h},["+",".join(f"({q},{w})" for q,w in rows)+"]⟩)")
            power=f"⟨{d},{bs[-1]},{R},12,["+",".join(entries)+"]⟩"
            statements=[f"  exact ForestCharacter.close ⟨{power},{a},{b}⟩ (by decide +kernel)"]
        name=ident(k,path)
        others.append((name,[f"theorem {name} : EmptyClass {D} {R} := by",*statements,""]))
        return f"Erdos889.ForestOther.P{p}.{name}"
    for k in range(2,p):
        R,D=crt_extend(0,old,p,-k)
        if k not in forest:
            bs=tuple(q for q in qs[:-1] if k%q==0)+(p,)
            rs=(0,)*(len(qs)-1)+((-k)%p,)
            c=dual_certificate(bs,rs,k)
            assert c and c.kind!="nonunit" and verify(c,bs,rs,k,tuple(map(cap,bs))), (p,k)
            forest[k]=["dual",k,bs,asdict(c)]
        roots.append((k,R,D,term(k,[],R,D,forest[k])))
    for i in range(0,len(others),16):
        batch=others[i:i+16]
        mod=f"E889ForestOther{p}B{i//16}"
        deps.add(mod)
        out=["import E889ForestCharacter","import E889TreeVerifier","",
             f"/-! Terminal residue exclusions at the missing prime {p}. -/",f"namespace Erdos889.ForestOther.P{p}",
             "open ResidueBranches","set_option maxHeartbeats 0","set_option maxRecDepth 24000",""]
        for _,lines in batch: out.extend(lines)
        out.extend([f"end Erdos889.ForestOther.P{p}",f"#print axioms Erdos889.ForestOther.P{p}.{batch[-1][0]}",""])
        (FC/(mod+".lean")).write_bytes("\n".join(out).encode())
    out=assembly_lines(p,sorted(deps),ns)
    loc=out.index(next(line for line in out if line.startswith("private theorem closes1")))
    out[loc:loc]=[f"private theorem closes{k} : EmptyClass {D} {R} := {expr}" for k,R,D,expr in roots]+[""]
    mod=f"E889ForestPrime{p}"
    (FC/(mod+".lean")).write_bytes("\n".join(out).encode())
    return mod,len(others),len(deps)


if __name__=="__main__":
    opts=argparse.ArgumentParser()
    opts.add_argument("primes",nargs="+",type=int)
    for p in opts.parse_args().primes:
        print(*emit(p),flush=True)
