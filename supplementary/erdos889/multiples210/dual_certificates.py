"""Sparse, checkable linear consequences of the logarithm rows at a first hit."""
from dataclasses import dataclass
from functools import cache, lru_cache
from math import gcd, prod

from exponent_rank_pilot import factors, log_table
from low_prime_lattice_bound import cap
from recursive_offset_sieve import PRIMES


@dataclass(frozen=True)
class LogRow:
    q: int
    order: int
    coeffs: tuple
    rhs: int


@dataclass(frozen=True)
class Certificate:
    kind: str
    modulus: int = 1
    scale: int = 1
    base: int | None = None
    rhs: int = 0
    weights: tuple = ()
    bad_q: int | None = None


@cache
def _coeffs(bases, q):
    return tuple(log_table(q)[b % q] for b in bases)


def log_rows(bases, residues, d):
    """Return full multiplicative-group log rows for the unit observations."""
    bases = tuple(bases)
    return [LogRow(q, q-1, _coeffs(bases,q), log_table(q)[(v+d) % q])
            for q,v in zip(PRIMES,residues) if q > 2 and q not in bases and (v+d) % q]


@cache
def _parts(order):
    parts = []
    for prime in factors(order):
        power = prime
        while order % (power * prime) == 0:
            power *= prime
        parts.append((prime, power))
    return parts


def _groups(rows):
    groups = {}
    for row in rows:
        for prime, power in _parts(row.order):
            groups.setdefault(prime, []).append((row,power))
    return groups


def _add(left, a, right, b, mod):
    values, weights = left
    others, other_weights = right
    terms = {q:a*w % mod for q,w in weights.items()}
    for q,w in other_weights.items():
        terms[q] = (terms.get(q,0) + b*w) % mod
    return (tuple((a*x+b*y) % mod for x,y in zip(values,others)),
            {q:w for q,w in terms.items() if w})


def _mul(row, a, mod):
    v, weights = row
    return tuple(x*a % mod for x in v), {q:a*w % mod for q,w in weights.items() if a*w % mod}


def _reduced_cert(kind, modulus, scale, base, rhs, weights):
    common = gcd(modulus, scale, *weights.values()) if kind=="exponent" else gcd(modulus,*weights.values())
    if kind=="inconsistent":
        rhs //= common
    return Certificate(kind,modulus//common,scale//common if kind=="exponent" else 1,base,rhs,
                       tuple(sorted((q,w//common) for q,w in weights.items() if w)))


@lru_cache(maxsize=4096)
def _plans(bases, count, keep):
    groups = _groups(LogRow(q,q-1,_coeffs(bases,q),0) for q in PRIMES[:count] if q>2 and q not in bases)
    return tuple(plan for group in groups.values() for plan in _local(bases,group,keep))


def _local(bases, group, keep):
    """Eliminate all other columns over one prime power, tracking every row.

    For a nonunit pivot g the multiple (modulus/g)*pivot also eliminates its
    column; retaining this consequence preserves completeness in the quotient.
    """
    modulus = max(power for _,power in group)
    rows = []
    for row,power in group:
        lift = modulus//power
        rows.append((tuple(lift*v%modulus for v in row.coeffs),{row.q:lift}))
    cols = [i for i in range(len(bases)) if i != keep]
    for j in cols:
        choices = [(gcd(vals[j],modulus), len(ws), i) for i,(vals,ws) in enumerate(rows) if vals[j]]
        if not choices:
            continue
        g,_,i = min(choices)
        pivot = rows.pop(i)
        u = pow(pivot[0][j]//g,-1,modulus)
        pivot = _mul(pivot,u,modulus)
        rows = [_add(row,1,pivot,-(row[0][j]//g),modulus) if row[0][j] else row for row in rows]
        if g>1:
            rows.append(_mul(pivot,modulus//g,modulus))
        rows = [row for row in rows if row[1]]
    if keep is None:
        return [_reduced_cert("inconsistent",modulus,1,None,0,ws) for values,ws in rows if ws]
    choices = [(gcd(vals[keep],modulus),len(ws),i) for i,(vals,ws) in enumerate(rows) if vals[keep]]
    if not choices:
        return []
    scale,_,i = min(choices)
    pivot = rows[i]
    values,ws = _mul(pivot,pow(pivot[0][keep]//scale,-1,modulus),modulus)
    return [_reduced_cert("exponent",modulus,scale,bases[keep],0,ws)]


def _merge(certificates):
    """CRT for scaled unit columns, lifted back to weights on the original rows."""
    N = prod(c.modulus for c in certificates)
    H = prod(c.scale for c in certificates)
    weights = {}
    B = 0
    for c in certificates:
        m = c.modulus//c.scale
        other = N//c.modulus
        a = other*((H//c.scale)*pow(other,-1,m) % m)
        B += a*c.scale*c.rhs
        for q,w in c.weights:
            weights[q] = (weights.get(q,0)+a*w) % N
    return _reduced_cert("exponent",N,H,certificates[0].base,(B%N)//H,weights)


def verify(cert,bases,residues,d,caps=None):
    """Independent replay of every divisibility, coefficient, RHS, and cap."""
    bases = tuple(bases)
    caps = tuple(map(cap,bases)) if caps is None else tuple(caps)
    if cert.kind=="nonunit":
        targets = dict(zip(PRIMES,residues))
        q = cert.bad_q
        return q in targets and (((targets[q]+d)%q==0) != (q in bases))
    rows = {r.q:r for r in log_rows(bases,residues,d)}
    N,H = cert.modulus,cert.scale
    if N<=0 or H<=0 or N%H or any(q not in rows or w<0 or (w*rows[q].order)%N for q,w in cert.weights):
        return False
    coeff = tuple(sum(w*rows[q].coeffs[i] for q,w in cert.weights)%N for i in range(len(bases)))
    rhs = sum(w*rows[q].rhs for q,w in cert.weights)%N
    if cert.kind=="inconsistent":
        return all(v==0 for v in coeff) and rhs==cert.rhs and rhs!=0
    if cert.kind!="exponent" or cert.base not in bases:
        return False
    j = bases.index(cert.base)
    return (coeff==tuple(H%N if i==j else 0 for i in range(len(bases))) and H*cert.rhs==rhs
            and (1+(cert.rhs-1)%(N//H))>caps[j])


def dual_certificate(bases,residues,d,caps=None):
    """Return a verified sparse rejection certificate, or None on an open state."""
    bases = tuple(bases)
    caps = tuple(map(cap,bases)) if caps is None else tuple(caps)
    if len(bases)!=len(caps) or len(set(bases))!=len(bases) or len(residues)>len(PRIMES):
        raise ValueError("invalid bases, caps, or residue count")
    for q,v in zip(PRIMES,residues):
        if (((v+d)%q==0) != (q in bases)):
            return Certificate("nonunit",bad_q=q)
    targets = {q:log_table(q)[(v+d)%q] for q,v in zip(PRIMES,residues) if q>2 and q not in bases}
    def value(plan):
        return sum(w*targets[q] for q,w in plan.weights) % plan.modulus
    for plan in _plans(bases,len(residues),None):
        rhs = value(plan)
        if rhs:
            reject = Certificate("inconsistent",plan.modulus,rhs=rhs,weights=plan.weights)
            assert verify(reject,bases,residues,d,caps)
            return reject
    for j in range(len(bases)):
        parts = []
        for plan in _plans(bases,len(residues),j):
            rhs = value(plan)
            assert rhs % plan.scale == 0
            parts.append(Certificate("exponent",plan.modulus,plan.scale,plan.base,rhs//plan.scale,plan.weights))
        if not parts:
            continue
        combined = _merge(parts)
        if (1+(combined.rhs-1)%(combined.modulus//combined.scale)) <= caps[j]:
            continue
        for c in sorted(parts,key=lambda c:(len(c.weights),c.modulus),reverse=True):
            trial = [other for other in parts if other is not c]
            if trial:
                smaller = _merge(trial)
                if (1+(smaller.rhs-1)%(smaller.modulus//smaller.scale)) > caps[j]:
                    parts = trial
                    combined = smaller
        assert verify(combined,bases,residues,d,caps)
        return combined
    return None
