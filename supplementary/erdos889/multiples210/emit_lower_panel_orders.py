"""Specialize the common finite proofs for the four remaining character orders."""
import argparse
import re

from emit_high_panel import FC, produce, proof, write


def substitute_numbers(source, substitutions):
    return re.sub(r'(?<![\w])(?:'+ '|'.join(str(x) for x in sorted(substitutions,reverse=True))+r')(?![\w])',
                  lambda m:str(substitutions[int(m.group())]), source)


def checked_template(suffix):
    text=(FC/f'E889HighPanelB23087E5{suffix}.lean').read_text(encoding='utf8')
    return text.split('namespace Erdos889.HighPanel.B23087E5\n',1)[1].split('\nend Erdos889.HighPanel.B23087E5',1)[0].strip()


def glue(ell,pref,ns,extra,size,rows):
    arithmetic='Arithmetic.'
    indexes=([pref+'Sorted',pref+'Erasure',pref+'InputsFixed'] if ell==7 else [pref+'Index'])
    imports=['E889BandClosure','E889HighPanelArithmetic','E889HighPanelB23087E5PrimeCoverage',
             pref+'Ordinary',*indexes,pref+'InputsCharacters',
             'Mathlib.NumberTheory.PrimeCounting']
    lines=[*(f'import {name}' for name in imports),'',
           f'/-! A verified order-{ell} panel using the shared lower-band prime index. -/',f'namespace {ns}',
           'set_option maxRecDepth 65536','set_option maxHeartbeats 0','',
           f'instance primeOrder : Fact (Nat.Prime {ell}) := ⟨by decide⟩',
           f'instance arithmeticLaws : Arithmetic.Laws {ell} where',
           '  ratio := by decide +kernel','  unit := by decide +kernel','']
    lines.append(substitute_numbers(checked_template('Layout'),{4:ell-1,5:ell,16:(ell-1)**2,55:rows,880:rows*(ell-1)**2}))
    lines.append(substitute_numbers(checked_template('Result'),{2818:size,330:extra}))
    bridge=substitute_numbers(checked_template('Bridge'),{5:ell,6:ell+1,55:rows,330:extra})
    verified=substitute_numbers(checked_template('Verified'),{5:ell}).replace('five_divides','divides').replace('all_primes ','B23087E5.all_primes ')
    verified=verified.split(f'{ell} ∣ (n+k).factorization p := by',1)[0]+f'{ell} ∣ (n+k).factorization p :=\n  Arithmetic.lower_divisibility verifiedPanel sol pp lo hi kp kl hit prior'
    for old,new in [('transform_eq_vector panel',f'{arithmetic}to_vector {ell} panel'),
                    ('transform_error_row panel',f'{arithmetic}error_row {ell} panel'),
                    ('transform_error_absent panel',f'{arithmetic}error_absent {ell} panel'),
                    ('vector_ne_zero panel',f'{arithmetic}nonzero (ell:={ell}) panel'),
                    ('key_ne_of_code_ne panel',f'{arithmetic}different (ell:={ell}) panel'),
                    ('key_ne_zero panel',f'{arithmetic}key_nonzero (ell:={ell}) panel'),
                    ('vector5]',f'{arithmetic}vector]'),('vector5 panel',f'{arithmetic}vector {ell} panel'),
                    ('transform5 panel',f'{arithmetic}transform {ell} panel'),('raw5 panel',f'{arithmetic}raw {ell} panel')]:
        bridge=bridge.replace(old,new)
        verified=verified.replace(old,new)
    lines += [bridge,verified,f'end {ns}',f'#print axioms {ns}.verifiedPanel',f'#print axioms {ns}.divides','']
    write(pref+'Verified',lines)


def combine_indexes(pref,ns,sources):
    index=[f'import {pref}Inputs','', '/-! The sorted dictionary, erasure keys and fixed-column checks. -/',f'namespace {ns}',
           'set_option maxRecDepth 65536','set_option maxHeartbeats 0','']
    for src in sources:
        body=src.split('set_option maxHeartbeats 0\n',1)[1].split('\nend '+ns,1)[0].strip()
        index.extend([body,''])
    index.extend([f'end {ns}',f'#print axioms {ns}.sorted_checked',f'#print axioms {ns}.erasure_checked',f'#print axioms {ns}.fixed_checked',''])
    write(pref+'Index',index)


def emit(ell):
    pref,ns,ordinary,extra,size,rows,small = produce(23087,6500,ell,share_lower=True)
    names = [pref, pref+'Inputs']
    indexes=[]
    for suffix,pred,start,end,block,applied in [
            ('Sorted','adjacent',0,size-1,96,True), ('Ordinary','ordinaryOK',0,ordinary,32,True),
            ('Erasure','extraOK',0,extra,32,True), ('Fixed','fixedColumn',0,small,12,False),
            ('Characters','rowIsGood',0,rows,2,False)]:
        if ell!=7 and suffix in ('Sorted','Erasure','Fixed'):
            indexes.append(proof(pref if applied else pref+'Inputs',ns,suffix,pred,start,end,block,applied,source_only=True))
        else:
            names.append(proof(pref if applied else pref+'Inputs',ns,suffix,pred,start,end,block,applied))
    if ell!=7:
        combine_indexes(pref,ns,indexes)
        names=[pref,pref+'Inputs',pref+'Index',pref+'Ordinary',pref+'InputsCharacters']
    glue(ell,pref,ns,extra,size,rows)
    print(' '.join([*names,pref+'Verified']),flush=True)


if __name__ == '__main__':
    opts=argparse.ArgumentParser()
    opts.add_argument('orders',nargs='*',type=int,help='one or more of 7, 11, 13, and 17')
    orders=opts.parse_args().orders or [7,11,13,17]
    if any(e not in (7,11,13,17) for e in orders):
        opts.error('the remaining orders are 7, 11, 13 and 17')
    for order in orders:
        emit(order)
