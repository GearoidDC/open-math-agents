"""Emit sparse prime-only key checks for order-five upper projection pages."""
from argparse import ArgumentParser
from pathlib import Path

import numpy as np

from exceptional_rank_survey import primes_up_to
from emit_high_panel import tape
from upper_periodic_projection import geometry


def emit(start,stop,primes,qs,logs,weights,owned=False):
    bases=np.array([p for p in primes if start <= p < stop])
    values=(weights @ np.array([t[bases%q] for q,t in zip(qs,logs)])) % 5
    entries=[]
    keys=[]
    for prime,column in zip(bases,values.T):
        pivot=next(int(x) for x in column if x)
        inv=pow(pivot,-1,5)
        key=sum((int(x)*inv%5)*5**i for i,x in enumerate(column))
        entries.append(f'  ({prime},{key})')
        keys.append(key)
    payload=',\n'.join(entries)
    width=stop-start
    ns=f'Page{start}'
    module=f'E889UpperPrimeKeys{start}'
    if start==23088 and width==4096:
        data='(OrderFivePage.reference[j]?).getD 0'
        planes='(OrderFivePage.checked j).symm'
    else:
        data=f'OrderFivePage.plane {start} {width} j'
        planes='rfl'
    path=Path(__file__).resolve().parents[1]/'formal-conjectures'/(module+'.lean')
    extra=''
    tables=f'def entries : List Entry := [\n{payload}]'
    if owned:
        extra=f'''private theorem owners : entries.all ownPred=true := by decide +kernel

theorem owned {{b : ℕ}} (range : {start}≤b ∧ b<{stop} ∧ b.Prime) :
    owner (key b)=if 23087<b then b else 0 :=
  owner_of_page (by decide) (by decide) coverage certified owners range
'''
        tab_p=tape('primeData',bases.tolist())
        tab_k=tape('keyData',keys)
        tables=f'open HighPanel\n{tab_p}\n{tab_k}\n\ndef entries : List Entry := (List.range {len(keys)}).map fun i => (primeData.get i,keyData.get i)'
    imp='E889UpperFiveOwner' if owned else 'E889UpperPrimeKeys'
    text=f'''import {imp}

/-! The sparse normalized order-five dictionary for every prime between
{start} and {stop-1}, inclusive. -/
namespace Erdos889.UpperPeriodic.PrimeKeys.{ns}
set_option exponentiation.threshold 2200000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

{tables}

private def data (j : ℕ) := {data}
private theorem planes (j : Fin 19) : data j.val=OrderFivePage.plane {start} {width} j.val := {planes}

theorem coverage : entries.map Prod.fst=bases {start} {width} := by decide +kernel

private theorem verified : entries.all (rowOK data {start} {width}) = true := by decide +kernel

theorem certified (e : Entry) (mem : e∈entries) : key e.1=e.2 ∧ e.2≠0 :=
  from_rows planes verified e mem

theorem nonzero {{p : ℕ}} (lo : {start}≤p) (hi : p<{stop}) (pr : p.Prime) : key p≠0 :=
  key_nonzero (by decide) (by decide) coverage certified lo hi pr
{extra}
end Erdos889.UpperPeriodic.PrimeKeys.{ns}
#print axioms Erdos889.UpperPeriodic.PrimeKeys.{ns}.certified
#print axioms Erdos889.UpperPeriodic.PrimeKeys.{ns}.nonzero
'''
    path.write_text(text,encoding='utf-8')
    print(module,len(bases),'keys,',path.stat().st_size,'bytes')


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('start',type=int,nargs='+')
    parser.add_argument('--width',type=int,default=4096)
    parser.add_argument('--stop',type=int,default=451794)
    parser.add_argument('--owned',action='store_true')
    args=parser.parse_args()
    primes=primes_up_to(451793)
    _,qs,logs,weights=geometry(primes,5)
    for start in args.start:
        emit(start,min(args.stop,start+args.width),primes,qs,logs,weights,args.owned)
