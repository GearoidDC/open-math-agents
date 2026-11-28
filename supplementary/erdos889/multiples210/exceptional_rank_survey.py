"""Test the two seven-prime offsets for every possible least missing prime.

Run python exceptional_rank_survey.py. Only Python's standard library is needed.
The output is an exploratory certificate survey, not a Lean theorem.
"""
from collections import Counter
from math import isqrt, prod
from time import perf_counter

from exponent_rank_pilot import factors, log_table

OFFSETS = (510510, 570570)
UPPER = 690000
SMALL_PRIME_LIMIT = 1000


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (limit - p*p)//p)
    return [p for p in range(2, limit+1) if sieve[p]]


def null_rows(support, ell, witnesses):
    """Relations among the support columns, in the order witnesses appear."""
    pivots = {}
    relations = []
    for q in witnesses:
        if q in support or (q-1) % ell:
            continue
        table = log_table(q)
        row = [table[r % q] % ell for r in support]
        coeffs = {q: 1}
        for i in range(len(row)):
            val = row[i]
            if not val:
                continue
            if i not in pivots:
                inv = pow(val, -1, ell)
                pivots[i] = ([v * inv % ell for v in row],
                             {a: v*inv % ell for a, v in coeffs.items() if v})
                break
            pivot, weights = pivots[i]
            row = [(a-val*b) % ell for a, b in zip(row, pivot)]
            for prime, weight in weights.items():
                coeffs[prime] = (coeffs.get(prime, 0) - val * weight) % ell
        else:
            cols = [(prime, weight, log_table(prime)) for prime, weight in coeffs.items() if weight]
            assert all(sum(v*logs[r % a] for a, v, logs in cols) % ell == 0 for r in support)
            relations.append(cols)
    return relations


def survey(k, primes, witnesses):
    support = factors(k)
    assert len(support) == 7 and prod(support) == k
    # Only prime orders with a nonzero support-null relation contribute.
    orders = sorted({ell for q in witnesses for ell in factors(q-1)})
    relations = {ell: null_rows(support, ell, witnesses) for ell in orders}
    eligible = [p for p in primes if k < p]
    last_order = Counter()
    live = []
    min_divisor = None
    worst_margin = None
    for p in eligible:
        cap = 650917 // (p.bit_length() - 1)
        divisor = 1
        for ell, rows in relations.items():
            for cols in rows:
                if sum(v*logs[p % q] for q, v, logs in cols) % ell:
                    divisor *= ell
                    break
            if divisor > cap:
                last_order[ell] += 1
                min_divisor = divisor if min_divisor is None else min(min_divisor, divisor)
                margin = divisor - cap
                worst_margin = margin if worst_margin is None else min(worst_margin, margin)
                break
        else:
            live.append(p)
    print(f"k={k} p={eligible[0]}..{eligible[-1]} examined={len(eligible)} "
          f"excluded={sum(last_order.values())} unresolved={len(live)} "
          f"min_certified_divisor={min_divisor} smallest_gap_over_cap={worst_margin}")
    print(f"  last prime order counts: {dict(sorted(last_order.items()))}")
    print(f"  unresolved primes: {live}")
    return len(eligible), live


def main():
    start = perf_counter()
    primes = primes_up_to(UPPER)
    witnesses = [q for q in primes if 2 < q <= SMALL_PRIME_LIMIT]
    examined = unresolved = 0
    for k in OFFSETS:
        before = perf_counter()
        count, left = survey(k, primes, witnesses)
        examined += count
        if left:
            print("  Retesting unresolved pairs with witness primes up to 2000.")
            _, left = survey(k, left, [q for q in primes if 2 < q <= 2000])
        unresolved += len(left)
        print(f"  seconds: {perf_counter()-before:.3f}", flush=True)
    print(f"ordinary q<={SMALL_PRIME_LIMIT}, fallback q<=2000, total_pairs={examined} unresolved={unresolved} "
          f"seconds={perf_counter()-start:.3f}")


if __name__ == "__main__":
    main()
