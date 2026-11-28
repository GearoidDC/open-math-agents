"""Independent modular oracle and replay checks for the recursive exponent sieve."""
from functools import cache
from math import prod
from random import Random
from exponent_rank_pilot import factors, log_table
from recursive_offset_sieve import PRIMES, lift, new_shape, step


@cache
def equations(bases, index):
    rows = {}
    for q in PRIMES[:index+1]:
        if q in bases or q == 2:
            continue
        logs = log_table(q)
        for ell in factors(q-1):
            m = ell
            while (q-1) % (m*ell) == 0:
                m *= ell
            rows.setdefault(ell, []).append((q, m, [logs[b%q] % m for b in bases]))
    return rows


def local_system(A, z, modulus, ell):
    """Diagonalize a linear system over Z/(ell^v), allowing nonunit pivots."""
    index = 1
    while A and A[0]:
        pivot = modulus
        where = None
        for i, row in enumerate(A):
            for j, x in enumerate(row):
                if x:
                    w = 1
                    while x % (w*ell) == 0:
                        w *= ell
                    if w < pivot:
                        pivot, where = w, (i,j)
                    if w == 1:
                        break
            if pivot == 1:
                break
        if where is None:
            break
        i,j = where
        A[0],A[i] = A[i],A[0]
        z[0],z[i] = z[i],z[0]
        unit = A[0][j]//pivot
        inv = pow(unit, -1, modulus)
        row = [x*inv % modulus for x in A[0]]
        target = z[0]*inv % modulus
        if target % pivot:
            return None
        nextA, nextZ = [], []
        for rhs, r in zip(z[1:], A[1:]):
            mul = r[j]//pivot
            nextA.append([(u-mul*v) % modulus for h,(u,v) in enumerate(zip(r,row)) if h!=j])
            nextZ.append((rhs-mul*target) % modulus)
        A,z = nextA,nextZ
        index *= modulus//pivot
    return None if any(z) else index


def oracle(bases, residues, d):
    targets = {q:(r+d)%q for q,r in zip(PRIMES,residues)}
    if any((a==0) != (q in bases) for q,a in targets.items()):
        return None
    index = 1
    for ell, rows in equations(bases,len(residues)-1).items():
        power = max(m for _,m,_ in rows)
        A = [[v*(power//m) for v in row] for _,m,row in rows]
        z = [(log_table(q)[targets[q]] % m)*(power//m) for q,m,_ in rows]
        local = local_system(A,z,power,ell)
        if local is None:
            return None
        index *= local
    return index


def path_checks():
    solutions = (1,2,3,4,6,7,8,10,12,15,16,18,22,24,26,30,36,42,46,48,60,70,78,80,96,120,190,222,330)
    count = 0
    for n in solutions:
        used, shapes = set(), []
        residues = []
        for index,q in enumerate(PRIMES):
            if q > 251:
                break
            nr = n%q
            residues.append(nr)
            for pos,(d,bases,origin) in enumerate(shapes):
                new = lift(bases, origin, index, nr+d)
                assert new is not None, (n,d,q)
                shapes[pos] = d,bases,new
            if nr:
                d = q-nr
                assert d not in used
                used.add(d)
                shape = new_shape(d,q,residues)
                assert shape is not None
                shapes.append(shape)
                assert set(shape[1]) == set(factors(n+d))
            for d,bs,v in shapes:
                true = []
                for b in bs:
                    u,e=n+d,0
                    while u%b==0:
                        u//=b
                        e+=1
                    true.append(e)
                delta=[e-u for e,u in zip(true,v)]
                for i,row in enumerate(step(bs,index)[0]):
                    assert delta[i]%row[i]==0
                    m=delta[i]//row[i]
                    delta=[x-m*y for x,y in zip(delta,row)]
                assert not any(delta)
                count+=1
    return count


def random_checks():
    rng = Random(889)
    for trial in range(3000):
        length = rng.randrange(5,30)
        bases = tuple(sorted(rng.sample(PRIMES[:length+5], rng.randrange(1,6))))
        d=rng.randrange(1,101)
        es=[rng.randrange(1,200) for _ in bases]
        v=prod(b**e for b,e in zip(bases,es))
        residues=[(v-d)%q for q in PRIMES[:length]]
        if trial%2:
            i=rng.randrange(length)
            residues[i]=rng.randrange(PRIMES[i])
        orig=(0,)*len(bases)
        for i,nr in enumerate(residues):
            orig=lift(bases,orig,i,nr+d)
            if orig is None:
                break
        ind=oracle(bases,residues,d)
        assert (orig is None)==(ind is None), (trial,bases,d,residues)
        if ind is not None:
            H=step(bases,length-1)[0]
            assert ind==prod(row[i] for i,row in enumerate(H)), (trial,bases,d,residues)
            assert all(sum(e*log_table(q)[b%q] for b,e in zip(bases,orig))%(q-1)
                       ==log_table(q)[(r+d)%q] for q,r in zip(PRIMES,residues)
                       if q not in bases and q>2)


def replay_prime(p, qmax=251):
    """Recheck each modular rejection in an actual tree with the local-ring solver."""
    from collections import Counter
    from low_prime_lattice_bound import affine_lattice
    from low_prime_lattice_enumeration import exponents
    from recursive_offset_sieve import best_shape, tuple_checked
    counts = Counter()
    def at(d, bs, residues):
        counts["local systems"] += 1
        ind = oracle(bs,residues,d)
        if ind is None:
            return None
        result = affine_lattice(bs,[(q,r+d) for q,r in zip(PRIMES,residues)])
        assert result is not None
        H,v = result
        assert prod(row[i] for i,row in enumerate(H)) == ind
        assert H == step(bs,len(residues)-1)[0]
        return d,bs,v
    def walk(original, residues):
        counts["nodes"] += 1
        shapes = []
        for d,bs in original:
            shape = at(d,bs,residues)
            if shape is None:
                return
            shapes.append(shape)
        (num,paths),d,bs,H,v = best_shape(shapes,len(residues)-1)
        if num <= 100 and paths <= 1000:
            for e in exponents(bs,H,v):
                counts["tuples"] += 1
                assert tuple_checked(d,bs,e,p)
            return
        q = PRIMES[len(residues)]
        assert q <= qmax, (p,q,original,residues)
        for nr in range(q):
            hit = (-nr)%q
            if hit==1 or any(hit==d0 for d0,_ in original):
                continue
            extended = original
            if hit:
                support = tuple(a for a,r in zip(PRIMES,residues) if a<=hit and (r+hit)%a==0)+(q,)
                extended = [*original,(hit,support)]
            walk(extended,(*residues,nr))
    j=PRIMES.index(p)
    for k in range(1,p):
        walk([(k,(*factors(k),p))],(0,)*j+((-k)%p,))
    print(f"p={p} independent recursion completed: {dict(counts)}",flush=True)


if __name__ == "__main__":
    import sys
    print("catalog exponent embeddings checked",path_checks(),flush=True)
    random_checks()
    print("Independent local-ring oracle passed all 3,000 feasible/perturbed systems.",flush=True)
    if len(sys.argv)>1:
        replay_prime(int(sys.argv[1]))
