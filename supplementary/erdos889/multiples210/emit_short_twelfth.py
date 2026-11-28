"""Short CRT trees with a checked twelfth-power rule at terminal states."""
import argparse
from math import prod
from pathlib import Path
from short_twelfth_tree import cut,characters
from emit_dual_tree_lean import FC,read_tree,tables
from emit_tree_shards import node_text

def leaf(index,R,D,d,q,bs,primes,missing=31):
    b=list(bs)
    B=b+[1]*(4-len(b))
    a=[f"a{i}" for i in range(len(b))]
    A=a+["0"]*(4-len(a))
    bstr=" ".join(map(str,B))
    S="({"+",".join(map(str,b))+"} : Finset ℕ)"
    f="*".join(f"{base}^{e}" for base,e in zip(B,A))
    v=d
    target=[]
    for x in b:
        e=0
        while v%x==0:
            e+=1
            v//=x
        target.append(e)
    assert v==1 and max(target)<12
    lines=[f"private theorem closes{index} : EmptyClass {D} {R} := by",
         "  intro n big sol res",
         f"  have sup := GcdSupport.explicit (q:={q}) (d:={d}) sol res (by decide) (by decide) (by decide)",
         f"    (by decide) (by decide) (by decide +kernel) (by decide) {S} (by decide +kernel) (by decide +kernel)"]
    lines.extend(f"  let {name} := (n+{d}).factorization {x}" for x,name in zip(b,a))
    lines.extend([f"  have product := Nat.prod_factorization_pow_eq_self (by omega : n+{d}≠0)",
                  f"  change (∏ b ∈ (n+{d}).primeFactors, b^(n+{d}).factorization b)=n+{d} at product",
                  "  rw [sup] at product",
                  f"  have fac : n+{d}={f} := product.symm.trans (by",
                  f"    norm_num [Finset.prod_insert,{','.join(a)},mul_assoc])"])
    for m in (3,4):
        rows,solution=characters(primes,R,d,b,m)
        assert all(w==v%m for w,v in zip(solution,target))
        pairs="["+",".join(f"({x},{y})" for x,y in rows)+"]"
        V=[f"v{i}" for i in range(len(b))]
        vs=" ".join(V+["0"]*(4-len(b)))
        conj=" ∧ ".join(f"{vi}.val={e}" for vi,e in zip(V,solution))
        lines+= [f"  have tab{m} : ∀ {' '.join(V)} : Fin {m}, test {m} {bstr} {vs} {pairs}=true →",
                 f"      {conj} := by decide +kernel"]
        args=" ".join(f"⟨{name}%{m},Nat.mod_lt _ (by decide)⟩" for name in a)
        bind=",".join(f"h{m}_{i}" for i in range(len(b)))
        lines+= [f"  obtain ⟨{bind}⟩ := tab{m} {args}",
                 f"    (sound (m:={m}) (rows:={pairs}) (by decide +kernel) res fac)",
                 "  dsimp only at "+" ".join(f"h{m}_{i}" for i in range(len(b)))]
    for i,(v,e) in enumerate(zip(a,target)):
        lines += [f"  have g{i} : {v}%12={e} := merge_residue (by decide) h3_{i} h4_{i}"]
    u="*".join(f"{x}^({v}/12)" for x,v in zip(b,a))
    if missing==37 and d==34 and (R+34)%37==0:
        lines+=["  have hit : 37∣n+34 := Nat.modEq_zero_iff_dvd.mp",
                f"    (((res.of_dvd (by decide : 37 ∣ {D})).add_right 34).trans (Nat.modEq_zero_iff_dvd.mpr (by decide : 37 ∣ {R}+34)))"]
        end="  apply ThirtyFourAt37.obstruct (z:=u) big sol hit"
    elif missing in (31,37) and d<=30:
        rule="impossible" if missing==31 else "small37"
        end=f"  apply {rule} (d:={d}) (u:=u) res (by decide) (by decide) big sol (by decide) (by decide)"
    else:
        end=f"  apply gap (d:={d}) (u:=u) res big sol (by decide) (by decide +kernel)"
    lines+=[f"  let u := {u}",end,
            "  rw [fac,"+",".join(f"Fourteen.group {x} {v} 12" for x,v in zip(b,a))+","+
               ",".join(f"g{i}" for i in range(len(b)))+"]",
            "  dsimp only [u]","  ring",""]
    return lines

def emit(k,p=31):
    from emit_dual_tree_lean import crt_extend,PRIMES
    R,D=0,1
    for q in PRIMES:
        R,D=crt_extend(R,D,q,-k if q==p else 0)
        if q==p: break
    root=cut(R,D,p)
    if root:
        leaves,nodes,paths=[],[],[(R,D)]
    else:
        leaves,nodes,paths=tables(read_tree(p,k))
    done=set()
    arr=[]
    ns=f"Erdos889.ShortTwelfth.K{k}" if p==31 else f"Erdos889.ShortTwelfth.P{p}K{k}"
    imports=["import E889TwelfthResidue"]
    if (p,k)==(37,34): imports.extend(["import E889ThirtyFourAt37","import E889FastShard"])
    text=[*imports,"",f"/-! Exhaustive short tree for a missing {p}. -/",f"namespace {ns}",
          "open ResidueBranches TwelfthTree", "set_option maxRecDepth 16000","set_option maxHeartbeats 0",""]
    def visit(i):
        if i in done: return
        done.add(i)
        R,D=paths[i]
        found=cut(R,D,p)
        if found:
            d,q,b,pr=found
            text.extend(leaf(i,R,D,d,q,b,pr,p))
        else:
            for a in nodes[i][1]:
                if a>0: visit(a-1)
            block=node_text(i,leaves,nodes,paths)
            if (p,k)==(37,34):
                from emit_fast_shards import node_data
                first=next(j for j,s in enumerate(block) if s.startswith("theorem closes"))
                block=node_data(i,leaves,nodes,paths)+[s.replace("TreeShard.node_sound","FastShard.node_sound")
                                                       for s in block[first:]]
            text.extend(block)
    visit(0)
    R,D=paths[0]
    text += [f"theorem closed : EmptyClass {D} {R} := @closes0",f"end {ns}",f"#print axioms {ns}.closed",""]
    name=f"E889ShortTwelfth{p}K{k}"
    (FC/(name+".lean")).write_bytes("\n".join(text).encode())
    print(name,len(done),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--prime",type=int,default=31)
    parser.add_argument("offsets",nargs="+",type=int)
    args=parser.parse_args()
    for k in args.offsets:
        emit(k,args.prime)
