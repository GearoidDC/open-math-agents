"""Emit root primitive-divisor certificates from the independently replayed forest."""
import argparse
import json
from math import prod
from pathlib import Path

from recursive_offset_sieve import PRIMES

HERE=Path(__file__).resolve().parent
FC=HERE.parent/'formal-conjectures'


def literal(D,R,node):
    _,d,bs,m,indices,weights=node
    assert len(bs)==len(weights)
    parts=[]
    for b,(scale,ws) in zip(bs,weights):
        pairs=','.join(f'({q},{w})' for q,w in ws)
        parts.append(f'({b},⟨{scale},[{pairs}]⟩)')
    return f'⟨⟨{d},{bs[-1]},{R},{m},[{",".join(parts)}]⟩,{indices[0]},{indices[1]}⟩'


def emit(p,group):
    forest=json.loads((HERE/'primitive-forest.json').read_text())
    rows=[(k,n) for q,k,n in forest if q==p and n[0]=='primitive']
    prior=prod(q for q in PRIMES if q<p)
    D=prior*p
    prefix=f'E889PrimitiveP{p}'
    ns=f'Erdos889.PrimitivePacket.P{p}'
    modules=[]
    for start in range(0,len(rows),group):
        chunk=rows[start:start+group]
        name=prefix+f'From{chunk[0][0]}'
        lines=['import E889PrimitivePacket','','/-! Root exclusions from pairs of primitive divisors. -/',
               f'namespace {ns}', 'open ResidueBranches','set_option maxHeartbeats 0','set_option maxRecDepth 40000','']
        for k,node in chunk:
            R=prior*((-k*pow(prior,-1,p))%p)
            lines.extend([f'private def cell{k} : Cell := {literal(D,R,node)}',
                          f'theorem closes{k} : EmptyClass {D} {R} := Cell.close cell{k} (by decide +kernel)',''])
        lines.extend([f'end {ns}', f'#print axioms {ns}.closes{chunk[-1][0]}',''])
        (FC/(name+'.lean')).write_bytes('\n'.join(lines).encode())
        modules.append(name)
    top=[*(f'import {name}' for name in modules),'','/-! The primitive-divisor root classes for this prime. -/',
         f'#print axioms {ns}.closes{rows[-1][0]}','']
    (FC/(prefix+'.lean')).write_bytes('\n'.join(top).encode())
    print(len(rows),*modules,prefix,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('p',type=int)
    parser.add_argument('--group-size',type=int,default=10)
    args=parser.parse_args()
    emit(args.p,args.group_size)
