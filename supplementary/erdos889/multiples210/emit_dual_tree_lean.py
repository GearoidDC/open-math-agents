"""Emit Lean first-hit case tables from the independently checked dual witnesses."""
import argparse
import json
from functools import cache
from pathlib import Path

from build_dual_tree import build
from exponent_rank_pilot import log_table
from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES

HERE = Path(__file__).resolve().parent
FC = HERE.parent / 'formal-conjectures'
OFFSETS = (11,12,14,18,21,22,24,26,28,30)


def read_tree(p,k):
    path=HERE/f'dual_tree_p{p}_k{k}.json'
    if path.is_file():
        return json.loads(path.read_text())
    data,_=build(p,k,433)
    path.write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode())
    return data


def crt_extend(r,m,q,target):
    return (r + m*(((target-r)*pow(m,-1,q))%q),m*q)


def tables(tree):
    p,k=tree['p'],tree['k']
    templates=[]
    lookup={}
    remap=[]
    for leaf in tree['leaves']:
        if leaf['kind']=='nonunit':
            raise ValueError(f'nonunit leaf: {leaf}')
        weights=tuple((q,w) for q,w,_,_ in leaf['terms'])
        base=leaf['base'] or 0
        item=(leaf['d'],max(leaf['bases']),weights,leaf['H'],leaf['N']//leaf['H'],base,cap(base) if base else 0)
        if item not in lookup:
            lookup[item]=len(templates)
            templates.append(item)
        remap.append(lookup[item])
    nodes=[None]*len(tree['nodes'])
    paths=[None]*len(nodes)
    def walk(ref,r,m,used):
        index=ref-1
        n=tree['nodes'][index]
        q=n['q']
        assert nodes[index] is None
        auto=tuple(used.get(h,0) for h in range(q))
        children=tuple(-1-remap[-a-1] if a<0 else a for a in n['children'])
        for h,a in enumerate(children):
            if a==0:
                assert h==1 or auto[h]
            elif a>0:
                nxt=used if h==0 else {**used,h:q}
                walk(a,*crt_extend(r,m,q,-h),nxt)
        nodes[index]=(q,children,auto)
        paths[index]=(r,m)
    r,m=0,1
    for q in PRIMES:
        r,m=crt_extend(r,m,q,-k if q==p else 0)
        if q==p: break
    walk(tree['root'],r,m,{k:p})
    assert all(x is not None for x in nodes)
    return templates,nodes,paths


@cache
def checked_log(q,x):
    assert x%q
    logs=log_table(q)
    answer=logs[x%q]
    assert pow(logs.index(1),answer,q)==x%q
    return answer


def replay_packed(p,k,leaves,nodes,paths):
    """Replay the compact checker tables against the CRT state of every edge."""
    for (q,refs,auto),(R,D) in zip(nodes,paths):
        assert len(refs)==len(auto)==q and D%q!=0
        for h,ref in enumerate(refs):
            r,m=crt_extend(R,D,q,-h)
            if ref==0:
                a=auto[h]
                assert h==1 or (a and a!=q and h<a and m%a==0 and (r+h)%a==0)
                continue
            if ref>0:
                assert paths[ref-1]==(r,m)
                continue
            d,fresh,weights,H,M,base,bound=leaves[-1-ref]
            assert 0<d<fresh and m%fresh==0 and (r+d)%fresh==0
            support=[a for a in PRIMES if a<=d and (r+d)%a==0]+[fresh]
            assert all(m%a==0 for a in PRIMES if a<=d)
            N=H*M
            assert all(m%a==0 and (w*(a-1))%N==0 for a,w in weights)
            target=sum(w*checked_log(a,(r+d)%a) for a,w in weights)%N
            for b in support:
                col=sum(w*checked_log(a,b) for a,w in weights)%N
                assert col==(H if b==base else 0)
            if base==0:
                assert target!=0
            else:
                assert base in support and target%H==0 and 1+(target//H-1)%M>bound==cap(base)


def array(xs):
    return '#['+','.join(map(str,xs))+']'


def chunks(text,name,typename,items):
    labels=[]
    for i in range(0,len(items),48):
        label=f'{name}Part{i//48}'
        labels.append(label)
        text.append(f'private def {label} : Array {typename} := #[\n  '+',\n  '.join(items[i:i+48])+']')
    # A balanced tree avoids a long chain of copying during kernel evaluation.
    def balanced(ls):
        if len(ls)==1: return ls[0]
        middle=len(ls)//2
        return f'({balanced(ls[:middle])} ++ {balanced(ls[middle:])})'
    text.append(f'def {name} : Array {typename} := {balanced(labels)}')


def write_table(p,k):
    tree=read_tree(p,k)
    leaves,nodes,paths=tables(tree)
    namespace=f'Erdos889.TreeVerifier.K{k}'
    text=['import E889PreparedTables','import E889TreeVerifier','',
          f'/-! Modular dual certificate data for first missing prime {p}, offset {k}. -/',
          f'namespace {namespace}','set_option maxRecDepth 8192','set_option maxHeartbeats 8000000','']
    groups={}
    items=[]
    for d,fresh,w,H,M,base,bound in leaves:
        if w not in groups:
            i=len(groups); groups[w]=i
            pairs=','.join(f'({q},{a})' for q,a in w)
            text.append(f'private def w{i} : List (ℕ × ℕ) := [{pairs}]')
        items.append(f'⟨{d},{fresh},w{groups[w]},{H},{M},{base},{bound}⟩')
    text.append('')
    chunks(text,'leaves','Leaf',items)
    text.append('')
    for i,(q,refs,auto) in enumerate(nodes):
        text.append(f'private def n{i} : Node := ⟨{q},{array(refs)},{array(auto)}⟩')
    text.append(f'def nodes : Array Node := {array(f"n{i}" for i in range(len(nodes)))}')
    text.extend(['',f'end {namespace}',''])
    dest=FC/f'E889Tree{p}K{k}.lean'
    dest.write_bytes('\n'.join(text).encode())
    @cache
    def depth(j):
        return 1+max((depth(a-1) for a in nodes[j][1] if a>0),default=0)
    R,D=paths[0]
    proof = [
        f'import E889Tree{p}K{k}','',
        f'/-! Checked global exclusion of offset {k} for least missing prime {p}. -/',
        f'namespace {namespace}','open Erdos889.ResidueBranches',
        'set_option maxRecDepth 65536','set_option maxHeartbeats 0','',
        f'theorem closed : EmptyClass {D} {R} := by',
        f'  have hc : checkTree PreparedTables.book leaves nodes {depth(0)+2} {D} {R} 0 = true := by decide +kernel',
        '  intro n big sol res',
        '  exact tree_sound PreparedTables.trusted leaves nodes hc big sol res',
        '',f'end {namespace}',f'#print axioms {namespace}.closed','']
    (FC/f'E889Proof{p}K{k}.lean').write_bytes('\n'.join(proof).encode())
    return dest.name, len(nodes), len(leaves), len(groups), dest.stat().st_size


if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('offsets',type=int,nargs='*')
    opts=arg.parse_args()
    for offset in opts.offsets or OFFSETS:
        print(write_table(31,offset),flush=True)
