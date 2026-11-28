"""Replay the low-prime families with quadratic characters of the two cyclotomic factors."""
import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path
from time import monotonic

from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES, lift, new_shape
from survey_twelfth import old_indices, target
from survey_zero_enumeration import projection

HERE = Path(__file__).resolve().parent
PRIME_INDEX = {p: i for i, p in enumerate(PRIMES)}


@cache
def root_data(q):
    legendre = tuple(pow(x, (q-1)//2, q) if x else 0 for x in range(q))
    data = []
    for x in range(q):
        u = pow(x, 4, q)
        data.append((pow(u, 3, q), (u+1) % q, (u*u-u+1) % q))
    return legendre, data


@cache
def possible(q, twelfth, kind):
    """Zero and the two character signs seen at this prime; -1 means all roots allowed."""
    legendre, data = root_data(q)
    return frozenset(legendre[row[kind]] for row in data if twelfth < 0 or row[0] == twelfth)


@cache
def candidates(d, kind):
    return tuple(q for q in PRIMES if q <= 2*d and any(row[kind] == 0 for row in root_data(q)[1]))


def old_support(d, kind, rs, powers):
    support = []
    for q in candidates(d, kind):
        idx = PRIME_INDEX[q]
        if idx < len(rs):
            if (rs[idx]+2*d) % q or 0 not in possible(q, powers[idx], kind):
                continue
        support.append(q)
    return tuple(support)


@cache
def parity_row(support, q):
    legendre, _ = root_data(q)
    return sum(1 << i for i, b in enumerate(support) if legendre[b % q] == q-1)


def rejects_smooth(d, kind, rs, powers):
    support = old_support(d, kind, rs, powers)
    if not support or (kind == 1 and support == (2,)):
        return True
    # An exponent row and its target are packed together, with target in bit zero.
    rows = {}
    for idx, target_power in enumerate(powers):
        q = PRIMES[idx]
        if q == 2 or q in support:
            continue
        signs = possible(q, target_power, kind) - {0}
        if not signs:
            return True
        if len(signs) != 1:
            continue
        row = 2*parity_row(support, q) + (q-1 in signs)
        while row > 1:
            pivot = row.bit_length()-1
            if pivot not in rows:
                rows[pivot] = row
                break
            row ^= rows[pivot]
        if row == 1:
            return True
    # Both factors lie strictly between successive squares for z > 1.
    return len(rows) == len(support) and all(row % 2 == 0 for row in rows.values())


def character_cut(d, rs):
    powers = tuple((r+d)*pow(d, -1, q) % q if d % q else -1
                   for q, r in zip(PRIMES, rs))
    return rejects_smooth(d, 1, rs, powers) and rejects_smooth(d, 2, rs, powers)


def family(p, k, extra=None):
    if k == 1:
        return Counter(successor=1)
    counts = Counter()
    start = (0,)*PRIME_INDEX[p] + ((-k) % p,)
    def visit(shapes, rs, used):
        counts["states"] += 1
        idx = len(rs)-1
        for d, bases, origin in shapes:
            periods = projection(bases, idx)
            if any(1+(v-1) % m > cap(b) for v, m, b in zip(origin, periods, bases)):
                counts["over_cap"] += 1
                return
            expected = target(d, bases)
            if extra and expected:
                reason = extra(d, rs, origin, periods, expected)
                if reason:
                    counts[reason] += 1
                    return
            if not expected or any(m % 12 or (v-e) % 12
                                   for v, e, m in zip(origin, expected, periods)):
                continue
            if ((p in (31, 37) and d <= 30)
                    or all(i < len(rs) and (rs[i]+2*d) % PRIMES[i] for i in old_indices(d))):
                counts["twelfth"] += 1
                return
            if character_cut(d, rs):
                counts["characters"] += 1
                if len(rs) == len(start):
                    counts["root_characters"] += 1
                return
        q = PRIMES[len(rs)]
        if q > 499:
            counts["unresolved"] += 1
            return
        counts["splits"] += 1
        counts["edges"] += q
        for h in range(q):
            if h == 1 or h in used:
                continue
            r = (-h) % q
            child = []
            for d, bases, origin in shapes:
                u = lift(bases, origin, idx+1, r+d)
                if u is None:
                    break
                child.append((d, bases, u))
            else:
                nxt = (*rs, r)
                if h:
                    more = new_shape(h, q, nxt)
                    if more is None:
                        continue
                    child.append(more)
                visit(child, nxt, used | {h} if h else used)
    visit([new_shape(k, p, start)], start, {k})
    return counts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--min", type=int, default=31)
    parser.add_argument("--max", type=int, default=443)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    families = json.loads((HERE/"exponent-offset-survey.json").read_text())["ranges"][0]["surviving_offsets_by_prime"]
    result = []
    totals = Counter()
    start = monotonic()
    for key, offsets in families.items():
        p = int(key)
        if args.min <= p <= args.max:
            for k in offsets:
                counts = family(p, k)
                totals.update(counts)
                result.append(dict(p=p, k=k, **counts))
            print(p, len(result), dict(totals), round(monotonic()-start, 1), flush=True)
    if args.output:
        args.output.write_text(json.dumps(result, separators=(",", ":")))
    return int(bool(totals["unresolved"]))


if __name__ == "__main__":
    raise SystemExit(main())
