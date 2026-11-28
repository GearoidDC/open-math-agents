"""Measure first-offset eliminations by discrete logarithms over small prime fields.

Run with Python 3. No external packages. This experiment produces counts,
not Lean certificates. All bounds on exponents are integral.
"""
from functools import cache
from math import gcd, isqrt, lcm
from time import monotonic


@cache
def factors(n):
    out = []
    for d in range(2, isqrt(n) + 1):
        if d * d > n:
            break
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        out.append(n)
    return tuple(out)


@cache
def log_table(q):
    """A primitive root and its exact table of discrete logarithms."""
    g = next(g for g in range(2, q) if all(pow(g, (q-1)//r, q) != 1 for r in factors(q-1)))
    logs = [-1] * q
    v = 1
    for j in range(q - 1):
        assert logs[v] == -1
        logs[v] = j
        v = v * g % q
    assert v == 1 and min(logs[1:]) == 0
    return logs


def unit_in_rowspan(p, support, modulus, witnesses, verify=False, capture=None):
    """Use invertible pivots only. Returned equations work also over prime powers."""
    width = len(support) + 1
    pivots = [None] * width
    for q in witnesses:
        if q in support:
            continue
        table = log_table(q)
        row = [table[b % q] % modulus for b in (*support, p)]
        tracked = verify or capture is not None
        weights = {q: 1} if tracked else None
        for j, x in enumerate(row):
            if not x:
                continue
            if pivots[j] is None:
                if gcd(x, modulus) != 1:
                    break
                inv = pow(x, -1, modulus)
                if tracked:
                    weights = {r: a * inv % modulus for r, a in weights.items()}
                if j == width - 1:
                    if verify:
                        check_unit_certificate(p, support, modulus, weights)
                    if capture is not None:
                        capture.update((r, a) for r, a in weights.items() if a)
                    return True
                pivots[j] = ([a * inv % modulus for a in row], weights)
                break
            pivot, coeffs = pivots[j]
            for h in range(j, width):
                row[h] = (row[h] - x * pivot[h]) % modulus
            if tracked:
                for r, a in coeffs.items():
                    weights[r] = (weights.get(r, 0) - x * a) % modulus
    return False


def check_unit_certificate(p, support, modulus, weights):
    """Replay the short certificate directly against discrete logarithms."""
    for q in weights:
        assert q < p and q not in support and (q - 1) % modulus == 0
    for b in (*support, p):
        total = sum(a * log_table(q)[b % q] for q, a in weights.items())
        assert total % modulus == int(b == p)


def certificates(p, support):
    """Return (ell, rows) certificates. Logs correspond to (*support, p)."""
    support = tuple(support)
    assert factors(p) == (p,) and p not in support
    cap = 650917 // (p.bit_length() - 1)
    by_order = {}
    for q in range(3, min(2000, p-1) + 1, 2):
        if factors(q) == (q,):
            for ell in factors(q-1):
                by_order.setdefault(ell, []).append(q)
    out = []
    divisor = 1
    for ell, eligible in sorted(by_order.items()):
        weights = {}
        if not unit_in_rowspan(p, support, ell, eligible, verify=True, capture=weights):
            continue
        rows = []
        for q, weight in sorted(weights.items()):
            table = log_table(q)
            t = (q - 1) // ell
            z = pow(table.index(1), t, q)
            logs = [table[b % q] % ell for b in (*support, p)]
            assert pow(z, ell, q) == 1 and z != 1
            assert all(pow(b, t, q) == pow(z, a, q) for b, a in zip((*support, p), logs))
            rows.append((q, t, z, weight, logs))
        out.append((ell, rows))
        divisor *= ell
        if divisor > cap:
            break
    return out


def run_prime(p, offsets=None, *, powers=False, verify=False, return_live=False):
    assert factors(p) == (p,)
    rows = {}
    for q in range(3, min(2000, p-1) + 1, 2):
        if factors(q) != (q,):
            continue
        for ell in factors(q-1):
            m = ell
            while (q-1) % m == 0:
                rows.setdefault(m, []).append(q)
                if not powers:
                    break
                m *= ell
    # If n+k < 2^650918, then e*floor(log2(p)) <= 650917.
    cap = 650917 // (p.bit_length() - 1)
    excluded = 0
    largest_live_divisor = 0
    dead_by_support = {}
    live_offsets = []
    checked = 0
    start = monotonic()
    for k in (range(1, p) if offsets is None else offsets):
        checked += 1
        support = factors(k)
        if support not in dead_by_support:
            divisor = 1
            for m, qs in sorted(rows.items()):
                if unit_in_rowspan(p, support, m, qs, verify=verify):
                    divisor = lcm(divisor, m)
                    if divisor > cap:
                        break
            dead_by_support[support] = divisor
        divisor = dead_by_support[support]
        if divisor > cap:
            excluded += 1
        else:
            largest_live_divisor = max(divisor, largest_live_divisor)
            live_offsets.append(k)
    if return_live:
        return live_offsets
    print(f"p={p}: eliminated {excluded}/{checked}, live {len(live_offsets)}, "
          f"max surviving divisor {largest_live_divisor}, exponent cap {cap}, "
          f"live examples {live_offsets[:12]}, {monotonic()-start:.2f}s", flush=True)
    return excluded == checked


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 4 and sys.argv[1] == "--sweep":
        lo, hi = map(int, sys.argv[2:])
        primes = [p for p in range(lo, hi + 1) if p >= 2 and factors(p) == (p,)]
        total = sum(p-1 for p in primes)
        failures = []
        start = monotonic()
        for index, p in enumerate(primes, 1):
            failures.extend((p, k) for k in run_prime(p, return_live=True))
            if index % 100 == 0:
                print(f"{index}/{len(primes)} primes, through {p}; {len(failures)} survivors", flush=True)
        print(f"Range [{lo},{hi}], {len(primes)} primes, {total} offset families, "
              f"{len(failures)} survivors {failures}, elapsed {monotonic()-start:.2f}s", flush=True)
        sys.exit()
    for prime in [31, 101, 211, 503, 1009, 2003]:
        run_prime(prime, verify=True)
    large = next(p for p in range(570571, 571000) if factors(p) == (p,))
    run_prime(large, [510510, 570570], verify=True)
    # A consecutive sweep makes the first successful test in this band reproducible.
    for prime in range(31, 504, 2):
        if factors(prime) == (prime,) and run_prime(prime):
            print("First fully eliminated prime in sweep:", prime)
            break
