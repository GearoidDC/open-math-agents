# A computational test of the largest solution in Erdős 889

The question here is whether 330 is the greatest positive integer $n$ with
the lowercase condition $v_1(n)=1$. The exhaustive computational replay
found zero unresolved cases. It covered 18,404,273,982 first-offset
families, expanded the remaining 2,071 into 31,556 recursive states, and
tested 3,953 terminal exponent tuples. It finished in 147.41 seconds on
the development machine. This is a proposed computer-assisted proof that
330 is the greatest solution. Lean checks the input bounds, supporting
theorems, and selected entire branches. The global computation still
needs a kernel-checked certificate and independent review.

## Replay

Install Python 3.10 or later and Node.js on the same path, then run the
following commands in the directory containing this file. The scripts use
the standard libraries. Keep Python assertions enabled. The first command
checks the entire range, regenerates and checks the intermediate list of
surviving offsets, and stops on any unresolved family. The second checks
the arithmetic on examples and replays the 31 case using a second solver.
The third rebuilds the modular systems for every nontrivial residual family.

```sh
python replay_rank_search.py
python audit_recursive_offset_sieve.py 31
python independent_recursive_audit.py --range 31 443
```

The existing `replay_multiples.py` checks the Lean sources against the
pinned formal-conjectures checkout. The principal new Lean statements are
in [E889RankProgress.lean](E889RankProgress.lean),
[E889RankReduction.lean](E889RankReduction.lean), and
[E889SecondMissing.lean](E889SecondMissing.lean).

## Why this covers every larger solution

The earlier kernel proofs give $10^{40}<n<2^{650917}$ and a least prime
$31\le p\le690000$ that does not divide $n$. Let $k$ be the unique
offset in $1,\ldots,p-1$ for which $p\mid n+k$. A prime greater than
an offset is fresh at that offset. Two distinct fresh primes are
incompatible with $v_1(n)=1$. Consequently the prime factors of $n+k$
are exactly $p$ and the factors of $k$. Every factor of $k$ divides
$n$ since it is smaller than $p$. The cited [candidate-family
theorem](E889CandidateFamilies.lean) also gives a kernel-checked upper
bound of $10^{53}$ on the number of possible candidates.

For a prime $q<p$ with $q\nmid k$, the product representing $n+k$
must equal $k$ modulo $q$. Discrete logarithms turn this into a linear
congruence on its exponents. The exponent $e$ of $p$ in $k$ is zero,
whereas the one in $n+k$ is positive. If a combination of congruences
isolates that coordinate modulo $m$, then $m\mid e$. Also
$e\lfloor\log_2 p\rfloor\le650917$. Incompatible divisibility and
size bounds eliminate the entire family. The direct survey replays each
successful combination against its target coefficient vector.

| First missing prime | Offset families covered | After the exponent tests |
| --- | ---: | ---: |
| 31 through 6,500 | 2,542,176 | 2,071 |
| Above 6,500 through 690,000 | 18,401,731,806 | 0 |

For the second row the same modular test applies to many primes at once.
An offset has at most two prime factors above 83, and at most one above
830. These bounds follow from $89^3>690000$ and $831^2>690000$, and
are checked in [E889RankGroups.lean](E889RankGroups.lean). Group the
primes from 89 to 829 in blocks of eight. For at least one block, every
prime factor of the offset except possibly one lies in the block or is
at most 83.

For each of the five prime orders $5,7,11,13,17$, the program builds
linear forms in the logarithms that vanish on the columns of these fixed
bases. It verifies the vanishing directly. The one additional base, if
present, would have to give a projected column proportional to the
column of $p$ for that order to fail to divide $e$. Exact normalized
vectors serve as dictionary keys. When the additional base is itself a
witness modulus, its missing logarithm is allowed to take every value,
and the corresponding coordinate direction is also tested. The run
finds no zero column for $p$ and no admissible proportional pair.
All five orders therefore divide $e$. Their product is 85,085, above
the uniform upper bound of 54,243 in this range.

## Discharging the 2,071 remaining families

Visit the next prime $q$ in order and try each residue of $n$ modulo
$q$. Residue zero means $q\mid n$. Each other residue prescribes a
first offset $d$. A repeated first offset immediately supplies two
fresh primes. Offset one is also excluded for the small witness primes
in this search, since a larger solution has $n+1$ prime or a prime
square, with all its prime divisors greater than $10^{20}$.

At each new positive first offset, $n+d$ has prime factors $q$ and
exactly the primes $a\le d$ for which the already known residues give
$a\mid n+d$. Lean proves this rule for every first hit. Each new residue
therefore constrains every previously recorded factorization as well.
The Python program maintains the full coset of exponent vectors
satisfying the logarithmic congruences using integer Hermite normal form.
An empty coset or an impossible positive exponent closes the branch.

When one factorization has a small enough set of exponent tuples, the
program enumerates them. The bit-budget pruning uses the integer lower
weight $\lfloor 1024\log_2 b\rfloor$ for each base $b$, evaluated by the bit length of an integer power. It
rounds the logarithm down so each true candidate stays in range.
Each terminal tuple must yield two fresh primes at the same offset, a
small prime divisor of $n+1$, or an integer already covered by the
classification through $10^{40}$. A timeout, unfinished branch, or
tuple without an exclusion makes the replay fail.

An independent implementation rebuilt the affine systems from scratch and
used a different exponent enumerator and direct modular powers. It
checked the 2,066 families with offset greater than one, visited 904,563
states and checked 12,184 tuples in 338 seconds. It also returned zero
unresolved cases. The five offset-one families are covered by the
[successor prime-factor theorem](E889SmallOffsets.lean).

## A shorter certificate for formalization

A second implementation closed the same 2,071 families without enumerating
any exponent tuples. It visited 282,889 states. After the initial rank
sieve, its largest required auxiliary prime was 433. For a compatible
affine lattice the possible values in one coordinate form an arithmetic
progression. Its step is the greatest common divisor of the entries in
that coordinate of the lattice basis. If the smallest positive member
exceeds the exponent cap, the branch closes.

```sh
python survey_zero_enumeration.py --qmax 433 --out replay-zero.json
```

The per-family outcomes are in [zero-offsets-full.json](zero-offsets-full.json).
A Lean verifier can check each rejection from modular equations. A
linear combination either has zero coefficients and a nonzero target, or
it isolates a positive exponent beyond its cap. The abstract combination
and both rejection rules are in [E889AffineCombination.lean](E889AffineCombination.lean).
What remains is to produce and verify the certificates for every grouped
comparison and every branch of the residue search.
