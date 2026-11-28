"""Emit and index the primitive terminal declarations in the complete CRT forest."""
import argparse
import json
from collections import defaultdict
from math import prod

from emit_primitive_packet import FC,HERE,literal
from recursive_offset_sieve import PRIMES


def walk(p,k,D,R,path,node):
    if node[0]=='primitive':
        yield p,k,path,D,R,node
    elif node[0]=='split':
        _,q,children=node
        inv=pow(D,-1,q)
        for h,child in enumerate(children):
            T=R+D*(((-h-R)*inv)%q)
            yield from walk(p,k,D*q,T,(*path,h),child)


def write_changed(path,text):
    data=text.encode()
    if not path.exists() or path.read_bytes()!=data:
        path.write_bytes(data)


def emit(size,fast_from):
    forest=json.loads((HERE/'primitive-forest.json').read_text())
    leaves=[]
    for p,k,root in forest:
        prior=prod(q for q in PRIMES if q<p)
        R=prior*((-k*pow(prior,-1,p))%p)
        leaves.extend(walk(p,k,prior*p,R,(),root))
    assert len(leaves)==1981
    modules=[]
    manifest=[]
    byp=defaultdict(set)
    for start in range(0,len(leaves),size):
        rows=leaves[start:start+size]
        number=1+start//size
        module=f'E889PrimitiveForestBatch{number:02}'
        fast=number>=fast_from
        lines=['import E889FastPrimitivePacket' if fast else 'import E889PrimitivePacket']
        if any(p==43 for p,*_ in rows): lines.append('import E889PrimitiveP43')
        lines.extend(['','/-! Primitive-divisor terminal classes in the CRT forest. -/',
               'namespace Erdos889.PrimitiveForest','open PrimitivePacket ResidueBranches',
               'set_option maxHeartbeats 0','set_option maxRecDepth 40000',''])
        for p,k,path,D,R,node in rows:
            stem=f'P{p}.k{k}'+''.join(f'_h{h}' for h in path)
            decl=f'Erdos889.PrimitiveForest.{stem}'
            if p==43 and not path:
                proof=f'PrimitivePacket.P43.closes{k}'
            else:
                lines.append(f'private def {stem}_data : Cell := {literal(D,R,node)}')
                method='closeFast' if fast else 'close'
                proof=f'Cell.{method} {stem}_data (by decide +kernel)'
            lines.extend([f'theorem {stem} : EmptyClass {D} {R} := {proof}',''])
            manifest.append(dict(p=p,k=k,path=path,D=D,R=R,module=module,decl=decl))
            byp[p].add(module)
        lines.extend(['end Erdos889.PrimitiveForest',f'#print axioms {decl}',''])
        write_changed(FC/(module+'.lean'),'\n'.join(lines))
        modules.append(module)
    top=[*(f'import {m}' for m in modules),'','/-! All primitive-divisor terminals of the low-prime forest. -/',
         f'#print axioms {manifest[-1]["decl"]}','']
    write_changed(FC/'E889PrimitiveForest.lean','\n'.join(top))
    (HERE/'primitive-lean-manifest.json').write_text(json.dumps(manifest,separators=(',',':')))
    print(len(leaves),len(modules),modules[0],modules[-1])


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--size',type=int,default=100)
    parser.add_argument('--fast-from',type=int,default=8)
    args=parser.parse_args()
    emit(args.size,args.fast_from)
