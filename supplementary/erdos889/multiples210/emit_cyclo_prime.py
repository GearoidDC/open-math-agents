"""Emit kernel-replayable full-prime root certificates for the cyclotomic smoothness test."""
import argparse
from itertools import combinations
from math import prod

from emit_dual_tree_lean import FC, crt_extend
from emit_short_twelfth import leaf
from survey_cyclotomic_characters import PRIMES, old_support, possible


def panel_text(d, residues, kind):
    qs = PRIMES[:len(residues)]
    powers = tuple((r+d)*pow(d, -1, q) % q if d % q else -1 for q, r in zip(qs, residues))
    bases = old_support(d, kind, residues, powers)
    witnesses = []
    if set(bases) - {2}:
        for length in range(1, len(bases)+1):
            for subset in combinations(bases, length):
                u = prod(subset)
                witness = next((q for q, target in zip(qs, powers) if q != 2 and q not in bases and
                                pow(u, (q-1)//2, q) not in possible(q, target, kind)), None)
                if witness is None:
                    raise ValueError(("nontrivial parity remains", d, kind, bases, u))
                witnesses.append((u, witness))
    return ('⟨['+','.join(map(str, bases))+'],['+
            ','.join(f'({u},{q})' for u, q in witnesses)+']⟩')


def emit_proof(p, k):
    R, D = 0, 1
    primes = [q for q in PRIMES if q <= p]
    residues = [0]*(len(primes)-1)+[(-k) % p]
    for q, r in zip(primes, residues):
        R, D = crt_extend(R, D, q, r)
    bases = tuple(q for q in primes if q <= k and k % q == 0)+(p,)
    lines = leaf(k, R, D, k, p, bases, primes, p)
    at = next(i for i, line in enumerate(lines) if line.startswith('  apply '))
    left = panel_text(k, residues, 1)
    right = panel_text(k, residues, 2)
    return ([lines[0].replace('private theorem', 'theorem'), *lines[1:at],
             f'  have eq : n+{k}={k}*u^12 := by',
             *['  '+line for line in lines[at+1:] if line],
             '  have large : 1<u := by',
             '    by_contra! low',
             '    have h := Nat.pow_le_pow_left low 12',
             '    clear * - h eq big',
             '    omega',
             f'  exact CycloPanel.obstruct res (by decide) large sol eq {left} {right}',
             '    (by decide +kernel) (by decide +kernel)', ''], R, D)


def module(p, name, offsets):
    ns = f'Erdos889.Cyclo.P{p}'
    lines = ['import E889CycloVerifier', 'import E889TwelfthTree', '',
             f'/-! Direct cyclotomic factor obstructions for the least missing prime {p}. -/',
             f'namespace {ns}', 'open TwelfthTree ResidueBranches',
             'set_option maxRecDepth 16000', 'set_option maxHeartbeats 0', '']
    for k in offsets:
        lines.extend(emit_proof(p, k)[0])
    lines.extend([f'end {ns}', f'#print axioms {ns}.closes{offsets[-1]}', ''])
    (FC/(name+'.lean')).write_bytes('\n'.join(lines).encode())


def assembly_lines(p, modules, ns):
    before = prod(q for q in PRIMES if q < p)
    D = before*p
    residues = [crt_extend(0, before, p, -k)[0] for k in range(1, p)]
    literal = '['+','.join(map(str, residues))+']'
    lines = [*(f'import {m}' for m in modules), '',
             f'/-! Excluding {p} as the least missing prime by its first residue. -/',
             f'namespace {ns}',
             'open ResidueBranches', 'set_option maxRecDepth 8000', '',
             f'private theorem closes1 : EmptyClass {D} {residues[0]} := by',
             '  intro n big sol res',
             f'  have h : {p}∣n+1 := Nat.modEq_zero_iff_dvd.mp',
             f'    (((res.of_dvd (by decide : {p}∣{D})).add_right 1).trans (by decide))',
             f'  have le := SmallOffsets.successor_divisor_large big sol (by decide : Nat.Prime {p}) h',
             '  omega', '',
             f'theorem divide {{n : ℕ}} (big : 330<n) (sol : v_l 1 n=1) (prior : {before}∣n) : {D}∣n := by',
             '  obtain ⟨w,hn⟩ := prior', f'  let i : Fin {p} := ⟨w%{p},Nat.mod_lt _ (by decide)⟩',
             f'  let R := {before}*i.val', f'  have res : Nat.ModEq {D} n R := by',
             f'    rw [hn]; exact (Nat.mod_modEq w {p}).symm.mul_left\' {before}',
             '  by_cases zero : i.val=0',
             '  · apply Nat.modEq_zero_iff_dvd.mp; simpa only [R,zero,mul_zero] using res',
             f'  have tab : ∀ t : Fin {p}, t.val≠0 → {before}*t.val∈({literal} : List ℕ) := by decide +kernel',
             f'  have done : ∀ r ∈ ({literal} : List ℕ), EmptyClass {D} r := by',
             *(f'    refine List.forall_mem_cons.mpr ⟨closes{k},?_⟩' for k in range(1, p)),
             '    simp', '  exact (done R (tab i zero) big sol res).elim', '',
             f'theorem force {{n : ℕ}} (big : 330<n) (sol : v_l 1 n=1)',
             f'    (prior : ∀ q : ℕ, q.Prime → q<{p} → q∣n) : {p}∣n := by',
             '  have dv0 : 1∣n := one_dvd _']
    partial = 1
    for idx, q in enumerate(q for q in PRIMES if q < p):
        lines += [f'  have dv{idx+1} : {partial*q}∣n :=',
                  f'    (by decide : Nat.Coprime {partial} {q}).mul_dvd_of_dvd_of_dvd dv{idx} (prior {q} (by decide) (by decide))']
        partial *= q
    lines += [f'  exact (by decide : {p}∣{D}).trans (divide big sol dv{idx+1})', '',
              f'end {ns}', f'#print axioms {ns}.divide', f'#print axioms {ns}.force', '']
    return lines


def aggregate(p, modules):
    (FC/f'E889CycloP{p}.lean').write_bytes(
        '\n'.join(assembly_lines(p, modules, f'Erdos889.Cyclo.P{p}')).encode())


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('prime', type=int)
    parser.add_argument('--test', type=int)
    parser.add_argument('--group-size', type=int, default=10)
    args = parser.parse_args()
    prefix = f'E889CycloP{args.prime}'
    if args.test:
        module(args.prime, prefix+f'Test{args.test}', [args.test])
    else:
        modules = []
        for start in range(2, args.prime, args.group_size):
            name = prefix+f'B{(start-2)//args.group_size}'
            module(args.prime, name, list(range(start, min(args.prime, start+args.group_size))))
            modules.append(name)
            print(name, flush=True)
        aggregate(args.prime, modules)
        print(prefix, flush=True)
