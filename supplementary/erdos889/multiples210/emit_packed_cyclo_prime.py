"""Emit compact prime-wide shape and factor certificates directly as Lean literals."""
import argparse
from math import prod

from emit_cyclo_prime import assembly_lines, panel_text
from emit_dual_tree_lean import FC, PRIMES
from emit_packed_root37 import rows, vector
from short_twelfth_tree import characters
from survey_twelfth import target


def emit(p, start=2, end=None, sliced=False):
    end = p if end is None else end
    primes = PRIMES[:PRIMES.index(p)+1]
    D = prod(primes)
    prior = D//p
    ns = f'Erdos889.PackedCyclo.P{p}'
    lines = ['import E889CycloPacket', '',
             f'/-! Compact cyclotomic exclusions at the prime {p}. -/',
             f'namespace {ns}', 'open CycloPacket ResidueBranches',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 20000', '']
    for k in range(start, end):
        R = prior*((-k*pow(prior, -1, p)) % p)
        residues = [R % q for q in primes]
        bases = tuple(q for q in primes if q <= k and k % q == 0)+(p,)
        exps = target(k, bases)
        assert exps
        three, t3 = characters(primes, R, k, bases, 3)
        four, t4 = characters(primes, R, k, bases, 4)
        assert tuple(x % 3 for x in exps) == t3 and tuple(x % 4 for x in exps) == t4
        a = panel_text(k, residues, 1)
        b = panel_text(k, residues, 2)
        lines += [f'private def cell{k} : Cell := ⟨{len(bases)},',
                  f'  ⟨{k},{p},{R},{vector(bases)},{vector(exps)},{rows(three)},{rows(four)}⟩,',
                  f'  {a}, {b}⟩',
                  f'theorem closes{k} : EmptyClass {D} {R} := close cell{k} (by decide +kernel)', '']
    lines += [f'end {ns}', f'#print axioms {ns}.closes{end-1}', '']
    if not sliced:
        lines.extend(assembly_lines(p, [], ns))
    suffix = f'From{start}' if sliced else ''
    module = f'E889PackedCycloP{p}{suffix}'
    (FC/(module+'.lean')).write_bytes('\n'.join(lines).encode())
    return module


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('prime', type=int)
    parser.add_argument('--group-size', type=int)
    args = parser.parse_args()
    p = args.prime
    if args.group_size:
        modules = [emit(p, lo, min(p,lo+args.group_size), True)
                   for lo in range(2, p, args.group_size)]
        ns = f'Erdos889.PackedCyclo.P{p}'
        (FC/f'E889PackedCycloP{p}.lean').write_bytes('\n'.join(assembly_lines(p,modules,ns)).encode())
        print(*modules, f'E889PackedCycloP{p}')
    else:
        print(emit(p))
