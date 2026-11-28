"""Run the experimental global search with Python 3 and Node.js.

Use python replay_rank_search.py from the published supplement. The input
bound is the Lean theorem for solutions above 330. This replay is an
independent computation outside the Lean kernel.
"""
from collections import Counter
import contextlib
import io
import json
from pathlib import Path
import subprocess
from time import monotonic

from exceptional_rank_survey import primes_up_to
from survey_exponent_offsets import survey
from recursive_offset_sieve import explore, orientations, powers, step


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    start = monotonic()
    here = Path(__file__).resolve().parent
    high = subprocess.run(["node", str(here/"grouped_rank_survey.cjs"),"6500","8"],
                          check=True,text=True,capture_output=True)
    grouped = json.loads(high.stdout.splitlines()[-1])
    assert grouped["failures"] == 0 and grouped["largestWitness"] < 6500
    print("Grouped modular checks passed.",grouped,flush=True)
    published = json.loads((here/"exponent-offset-survey.json").read_text())
    rows = [survey(31,443,True,verify=True),survey(449,6500,False,verify=True)]
    assert rows == published["ranges"]
    primes = [p for p in primes_up_to(690000) if 31<=p]
    total = sum(p-1 for p in primes)
    assert total == grouped["offsetPairs"] + sum(r["families"] for r in rows)
    assert len(primes) == grouped["highPrimes"] + sum(r["primes"] for r in rows)
    stats = Counter()
    covered = 0
    for row in rows:
        for prime, offsets in row["surviving_offsets_by_prime"].items():
            for k in offsets:
                # Replay even the offset-31 cases separately settled in Lean.
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    done = explore(int(prime),k,449,64,120,stats)
                if not done:
                    raise RuntimeError(out.getvalue())
                covered += 1
            orientations.cache_clear()
            powers.cache_clear()
            step.cache_clear()
    assert covered == sum(r["survivor_count"] for r in rows)
    assert stats["no witness"] == stats["unresolved leaves"] == 0
    print(json.dumps({"least_missing_primes":len(primes),"first_offset_families":total,
                      "recursive_families":covered,"recursive_counts":dict(stats),
                      "unresolved":0,"seconds":round(monotonic()-start,2)}),flush=True)


if __name__ == "__main__":
    main()
