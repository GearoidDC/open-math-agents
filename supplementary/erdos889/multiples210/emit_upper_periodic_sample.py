"""Emit the first upper-band 4,096-base page for the first order-five coordinate."""
from pathlib import Path

import numpy as np

from exceptional_rank_survey import primes_up_to
from exponent_rank_pilot import factors
from upper_periodic_projection import geometry


def pack(values):
    return hex(int.from_bytes(values.astype('<u2').tobytes(), 'little'))


def one_coordinate():
    first, width = 23088, 4096
    _, qs, logs, weights = geometry(primes_up_to(451793), 5)
    weights = weights[0]
    residues = [log[np.arange(first, first+width) % q] for q,log in zip(qs, logs)]
    expected = weights @ np.array(residues)
    rows = [(q, pack(log), int(w)) for q, log, w in zip(qs, logs, weights) if w]
    data = ',\n'.join(f'  ⟨{q}, {word}, {weight}⟩' for q, word, weight in rows)
    path = Path(__file__).resolve().parents[1] / 'formal-conjectures/E889UpperPeriodicSample.lean'
    path.write_text(f'''import E889UpperPeriodic

/-! First output coordinate of the order-five upper-band projection, at each
consecutive integer from 23088 to 27183. Each period is laid out in
little-endian 16-bit lanes. The reference word comes from separate scalar
integer dot products. Rows of zero weight are omitted. -/
namespace Erdos889.UpperPeriodic.Sample

set_option exponentiation.threshold 100000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private structure SampleRow where
  q : ℕ
  period : ℕ
  coefficient : ℕ

private def rows : List SampleRow := [
{data}]

def reference : ℕ := {pack(expected)}

theorem sample_projection :
    projectPage 16 {width} {first} rows SampleRow.q SampleRow.period SampleRow.coefficient = reference := by
  decide +kernel

theorem first_prime_coordinate :
    HighPanel.digit 16 (projectPage 16 {width} {first} rows SampleRow.q SampleRow.period SampleRow.coefficient)
      (23099-{first}) = 450 := by
  rw [sample_projection]
  decide +kernel

end Erdos889.UpperPeriodic.Sample
#print axioms Erdos889.UpperPeriodic.Sample.sample_projection
#print axioms Erdos889.UpperPeriodic.Sample.first_prime_coordinate
''',encoding='utf-8')
    print(path.name, len(rows), 'nonzero rows of', len(qs), 'reference range',
          int(expected.min()), int(expected.max()), path.stat().st_size, 'bytes')

def full_page():
    first, width, ell = 23088, 4096, 5
    _, qs, logs, weights = geometry(primes_up_to(451793), ell)
    expected = weights @ np.array([table[np.arange(first, first+width)%q]
                                   for q,table in zip(qs,logs)])
    data = []
    for i,(q,table) in enumerate(zip(qs,logs)):
        primitive = next(g for g in range(2,q)
                         if all(pow(g,(q-1)//d,q)!=1 for d in factors(q-1)))
        root=pow(primitive,(q-1)//ell,q)
        data.append(f'  ⟨{q},{root},{pack(table)},{pack(weights[:,i])}⟩')
    dim=len(weights)
    data=',\n'.join(data)
    pages=',\n  '.join(pack(row) for row in expected)
    p=23099
    key_vec=expected[:,p-first]%ell
    pivot=next(int(a) for a in key_vec if a)
    key=sum((int(a)*pow(pivot,-1,ell)%ell)*ell**i for i,a in enumerate(key_vec))
    path=Path(__file__).resolve().parents[1] / 'formal-conjectures/E889UpperPeriodicPage.lean'
    path.write_text(f'''import E889UpperPeriodic

/-! Complete first upper-band page of the order-five projection. Each of
the nineteen reference words comes from 4,096 independent scalar dot
products. We also verify the normalized projective key at the first prime
of the page. -/
namespace Erdos889.UpperPeriodic.OrderFivePage
open HighPanel

set_option exponentiation.threshold 100000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : Array Row := #[
{data}]

def reference : Array ℕ := #[
  {pages}]

def projected (j : ℕ) := projectPage 16 {width} {first} rows.toList Row.q Row.logs
  (fun r => digit 16 r.weights j)

theorem checked : ∀ j : Fin {dim}, projected j.val = (reference[j.val]?).getD 0 := by
  decide +kernel

def pageKey (b : ℕ) :=
  let entries := (List.range {dim}).map (fun j => digit 16 (projected j) (b-{first}) % {ell})
  let pivot := (entries.find? (· != 0)).getD 0
  let inv := ((List.range {ell}).find? (fun a => a*pivot%{ell} == 1)).getD 0
  entries.foldr (fun a n => a*inv%{ell}+{ell}*n) 0

theorem first_prime_key : pageKey {p} = {key} := by
  decide +kernel

end Erdos889.UpperPeriodic.OrderFivePage
#print axioms Erdos889.UpperPeriodic.OrderFivePage.checked
#print axioms Erdos889.UpperPeriodic.OrderFivePage.first_prime_key
''',encoding='utf-8')
    print(path.name, len(qs), 'rows,', dim*width, 'coordinates,', p, 'key', key,
          'reference range', int(expected.min()), int(expected.max()),path.stat().st_size,'bytes')


if __name__=='__main__':
    one_coordinate()
    full_page()
