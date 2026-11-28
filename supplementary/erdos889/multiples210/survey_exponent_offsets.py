"""Replay the full local offset survey through missing prime 6,500 and save its survivors."""
from pathlib import Path
from time import monotonic
import json

from exponent_rank_pilot import factors, run_prime


def survey(lo, hi, use_powers, verify=False):
    primes = [p for p in range(lo, hi + 1) if factors(p) == (p,)]
    live = {}
    for index, p in enumerate(primes, 1):
        offsets = run_prime(p, powers=use_powers, verify=verify, return_live=True)
        if offsets:
            live[str(p)] = offsets
        if index % 100 == 0:
            print(f"through {p}", flush=True)
    return {
        "least_missing_prime_range": [lo, hi],
        "witness_order_type": "prime powers" if use_powers else "primes",
        "primes": len(primes),
        "families": sum(p - 1 for p in primes),
        "survivor_count": sum(len(values) for values in live.values()),
        "surviving_offsets_by_prime": live,
    }


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true",
                        help="Replay each weighted modular row directly against its unit-vector target.")
    args = parser.parse_args()
    start = monotonic()
    rows = [survey(31,443,True,args.verify), survey(449,6500,False,args.verify)]
    data = {
        "factorization_bit_bound": 650918,
        "maximum_witness_prime": 2000,
        "ranges": rows,
        "primes": sum(row["primes"] for row in rows),
        "families": sum(row["families"] for row in rows),
        "survivors": sum(row["survivor_count"] for row in rows),
    }
    path = Path(__file__).resolve().with_name("exponent-offset-survey.json")
    path.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    for row in rows:
        print({k:v for k,v in row.items() if k != "surviving_offsets_by_prime"})
    print("Total", data["primes"], data["families"], data["survivors"],
          f"{monotonic()-start:.2f}s", path)
