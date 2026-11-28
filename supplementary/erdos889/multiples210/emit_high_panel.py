"""Write a kernel-replayable packed character panel and its sorted key index."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

import numpy as np

from banded_projective_survey import logarithms, normalized
from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors

FC = Path(__file__).resolve().parents[1] / 'formal-conjectures'


def write(name, lines):
    path = FC/(name+'.lean')
    content = '\n'.join(lines).encode()
    if not path.exists() or path.read_bytes()!=content:
        path.write_bytes(content)


def pack(values, width):
    values = [int(x) for x in values]
    assert all(0 <= x < 2**width for x in values)
    return sum(x << (i*width) for i, x in enumerate(values))


def tape(name, xs):
    width = max(1, max(xs).bit_length())
    blocks = [hex(pack(xs[j:j+32], width)) for j in range(0, len(xs), 32)]
    return f'private def {name} : Tape := ⟨{width},#[\n  '+',\n  '.join(blocks)+']⟩'


def produce(upper, lower, ell, share_lower=False):
    primes = primes_up_to(upper)
    cutoff = isqrt(upper)
    small = [p for p in primes if p <= cutoff]
    bases = [p for p in primes if p > cutoff]
    dim = next(i for i in range(1,100) if ell**i >= 2**44)
    qs = [p for p in bases if p%ell == 1][:len(small)+dim]
    tables = [logarithms(q,ell) for q in qs]
    def values(bs):
        return np.array([data[np.array(bs)%q] for q,data in zip(qs,tables)])
    mat = values(small)
    weights = np.eye(len(qs),dtype=np.int32)
    for j in range(len(small)):
        pivot = j+int(np.flatnonzero(mat[j:,j])[0])
        mat[[j,pivot]] = mat[[pivot,j]]
        weights[[j,pivot]] = weights[[pivot,j]]
        inv = pow(int(mat[j,j]),-1,ell)
        mat[j] = mat[j]*inv%ell
        weights[j] = weights[j]*inv%ell
        c = mat[j+1:,j,None].copy()
        mat[j+1:] = (mat[j+1:]-c*mat[j])%ell
        weights[j+1:] = (weights[j+1:]-c*weights[j])%ell
    weights = weights[len(small):]
    assert not np.any(weights @ values(small) % ell)
    projected = weights @ values(bases)%ell
    def keys(cols):
        return [sum(int(x)*ell**i for i,x in enumerate(col)) for col in normalized(cols,ell)]
    ordinary = keys(projected.T)
    extra, extra_base = [], []
    for row,q in enumerate(qs):
        w = weights[:,row]
        v = projected[:,bases.index(q)]
        extra += keys(np.vstack(((v+np.arange(ell)[:,None]*w)%ell,w)))
        extra_base += [q]*(ell+1)
    owners = {k:0 for k in [*ordinary,*extra]}
    for k,b in zip(ordinary,bases):
        if b>lower:
            assert k and owners[k]==0
            owners[k] = b
    assert all(owners[k]<=r for k,r in zip([*ordinary,*extra],[*bases,*extra_base]))
    sorted_keys = sorted(owners)
    indices = {k:i for i,k in enumerate(sorted_keys)}
    lane = ((len(qs)+1)*(ell-1)**2).bit_length()
    logwidth = (ell-1).bit_length()
    roots = [pow(next(g for g in range(2,q) if all(pow(g,(q-1)//d,q)!=1 for d in factors(q-1))),(q-1)//ell,q) for q in qs]
    rows = [f'  ⟨{q},{z},{hex(pack(lt,logwidth))},{hex(pack(weights[:,i],lane))}⟩'
            for i,(q,z,lt) in enumerate(zip(qs,roots,tables))]
    pref = f'E889HighPanelB{upper}E{ell}'
    ns = f'Erdos889.HighPanel.B{upper}E{ell}'
    if share_lower and (upper,lower)!=(23087,6500):
        raise ValueError('the shared prime table belongs to the lower band')
    shared_base = 'B23087E5.panel.bases' if share_lower else 'bases'
    data = [('import E889HighPanelB23087E5' if share_lower else 'import E889HighPanel'),'',f'/-! Packed projection for order {ell} below {upper}. -/',
            f'namespace {ns}', 'set_option maxRecDepth 8192','',
            'private def witnesses : Array Row := #[\n'+',\n'.join(rows)+']',
            *([] if share_lower else [tape('bases',bases)]),tape('ordinarySlots',[indices[k] for k in ordinary]),
            tape('extraSlots',[indices[k] for k in extra]),tape('keys',sorted_keys),
            tape('owners',[owners[k] for k in sorted_keys]),'',
            f'def panel : Panel := ⟨{ell},{logwidth},{lane},{dim},{lower},witnesses,{shared_base},ordinarySlots,extraSlots,keys,owners,{len(owners)}⟩',
            f'end {ns}','']
    write(pref,data)
    address_data=[]
    if not share_lower:
        addresses = {b:i for i,b in enumerate(bases)}
        index = [addresses[b] if b in addresses else min(factors(b)) for b in range(cutoff+1,upper+1)]
        address_data=[tape('addresses',index)]
    auxname = pref+'Inputs'
    aux = [f'import {pref}','import E889HighPanelCharacters','',
           '/-! Direct address certificate for the prime columns and fixed bases. -/',
           f'namespace {ns}',*address_data,tape('smallPrimes',small),'',
           *([] if share_lower else [f'def coversBase := covers panel addresses {len(bases)} {cutoff+1}']),
           f'def fixedColumn (i : ℕ) := killsOK panel (smallPrimes.get i)',
           'def rowIsGood := rowOK panel',
           f'theorem fixed_prime_coverage : ∀ b : Fin {cutoff+1}, b.val.Prime → ∃ i : Fin {len(small)}, smallPrimes.get i.val=b.val := by',
           '  decide +kernel', f'end {ns}','']
    write(auxname,aux)
    return pref, ns, len(bases), len(extra), len(owners), len(qs), len(small)


def proof(pref, ns, suffix, predicate, lo, hi, block, applied=True, *, source_only=False):
    name = pref+suffix
    expression = f'({predicate} panel)' if applied else predicate
    text = [f'import {pref}','',f'/-! Kernel verification of {predicate} on the packed character panel. -/',
            f'namespace {ns}', 'set_option maxRecDepth 65536','set_option maxHeartbeats 0','']
    terms = []
    for start in range(lo,hi,block):
        stop = min(start+block,hi)
        label = f'{predicate}At{start}'
        text += [f'private theorem {label} : Span {expression} {start} {stop} :=',
                 f'  span_finite (width:={stop-start}) (by decide +kernel)','']
        terms.append(label)
    while len(terms)>1:
        terms = [f'(span_join {terms[i]} {terms[i+1]})' if i+1 < len(terms) else terms[i] for i in range(0,len(terms),2)]
    label = f'{suffix[0].lower()+suffix[1:]}_checked'
    text += [f'theorem {label} : Span {expression} {lo} {hi} :=',
             '  '+terms[0],f'end {ns}',f'#print axioms {ns}.{label}','']
    if source_only:
        return '\n'.join(text)
    write(name,text)
    return name


def emit_prime_pages(pref, ns, lower, upper):
    bases = [p for p in primes_up_to(upper) if p>=lower]
    table = {b:i for i,b in enumerate(bases)}
    witnesses = [table[b] if b in table else min(factors(b)) for b in range(lower,upper+1)]
    size = len(bases)
    def join(labels):
        while len(labels)>1:
            labels = [f'(prime_join {labels[j]} {labels[j+1]})' if j+1<len(labels) else labels[j] for j in range(0,len(labels),2)]
        return labels[0]
    names = []
    for start in range(0,len(witnesses),2048):
        end = min(start+2048,len(witnesses))
        name = pref+f'Page{start//2048}'
        lines = [f'import {pref}','import E889HighPanelPageCoverage','',
                 '/-! A page of first-factor or prime-column witnesses. -/',f'namespace {ns}',
                 'set_option maxRecDepth 65536','set_option maxHeartbeats 0','']
        labels=[]
        for j in range(start,end,64):
            part = witnesses[j:min(j+64,end)]
            width=max(1,max(part).bit_length())
            lab=f'fragment{lower+j}'
            labels.append(lab)
            lines += [f'private theorem {lab} : PrimeSpan panel {size} {lower+j} {lower+j+len(part)} :=',
                      f'  prime_page panel (len:={len(part)}) {width} {hex(pack(part,width))} (by decide +kernel)','']
        label=f'page{start//2048}'
        lines += [f'theorem {label} : PrimeSpan panel {size} {lower+start} {lower+end} :=',
                  '  '+join(labels),f'end {ns}',f'#print axioms {ns}.{label}','']
        write(name,lines)
        names.append(name)
    combined=pref+'PrimeCoverage'
    lines = [*(f'import {name}' for name in names),'', '/-! All primes in the panel occur in its ordinary-column table. -/',
             f'namespace {ns}',f'theorem all_primes : PrimeSpan panel {size} {lower} {upper+1} :=',
             '  '+join([f'page{i}' for i in range(len(names))]),f'end {ns}',f'#print axioms {ns}.all_primes','']
    write(combined,lines)
    return [*names,combined]


if __name__ == '__main__':
    opts = ArgumentParser()
    opts.add_argument('--upper',type=int,default=23087)
    opts.add_argument('--lower',type=int,default=6500)
    opts.add_argument('--ell',type=int,default=5)
    args = opts.parse_args()
    if (args.upper,args.lower)==(23087,6500) and args.ell in (7,11,13,17):
        from emit_lower_panel_orders import emit
        emit(args.ell)
        raise SystemExit(0)
    pref,ns,ordinary,extra,size,rows,small = produce(args.upper,args.lower,args.ell)
    print(pref, ordinary, extra, size)
    print(proof(pref,ns,'Sorted','adjacent',0,size-1,96))
    print(proof(pref,ns,'Ordinary','ordinaryOK',0,ordinary,32))
    print(proof(pref,ns,'Erasure','extraOK',0,extra,32))
    print(proof(pref+'Inputs',ns,'Characters','rowIsGood',0,rows,2,False))
    print(proof(pref+'Inputs',ns,'Fixed','fixedColumn',0,small,12,False))
    print(' '.join(emit_prime_pages(pref,ns,isqrt(args.upper)+1,args.upper)))
