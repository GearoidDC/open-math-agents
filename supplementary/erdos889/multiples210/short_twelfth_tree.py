"""Find the first twelfth-power cut on each branch of an existing dual certificate."""
import argparse
from itertools import combinations, product
from math import gcd, prod

from emit_dual_tree_lean import read_tree, tables
from recursive_offset_sieve import PRIMES, new_shape, step


def characters(primes, residue, offset, bases, order):
    space = set(product(range(order), repeat=len(bases)))
    rows = []
    for q in primes:
        if q == 2 or q in bases:
            continue
        t = (q - 1) // gcd(q - 1, order)
        target = (residue + offset) % q
        values = {x for x in space if
                  prod(pow(b, t * e, q) for b, e in zip(bases, x)) % q == pow(target, t, q)}
        rows.append(((q, target), values))
    retained = space
    selected = []
    while len(retained)>1 and rows:
        index = min(range(len(rows)), key=lambda j: len(retained & rows[j][1]))
        label, values = rows.pop(index)
        smaller = retained & values
        if smaller == retained:
            break
        selected.append(label)
        retained = smaller
    if len(retained)!=1:
        raise ValueError("no unique character tuple")
    return selected, retained.pop()


def cut(residue, modulus, missing=31):
    primes = [p for p in PRIMES if modulus % p == 0]
    residues = [residue % p for p in primes]
    for prime in primes[10:]:
        offset = (-residue) % prime
        if not offset:
            continue
        small = missing in (31, 37) and offset <= 30
        special34 = missing==37 and offset==34 and (residue+34)%37==0
        if not small and not special34 and any(modulus % q or (residue + 2*offset) % q == 0
                             for q in PRIMES if q <= 2*offset and q % 8 == 1):
            continue
        shape = new_shape(offset, prime, residues)
        if shape is None:
            continue
        _, bases, origin = shape
        matrix = step(bases, len(primes) - 1)[0]
        if any(x % 12 for row in matrix for x in row):
            continue
        rem = offset
        target = []
        for b in bases:
            e = 0
            while rem % b == 0:
                e += 1
                rem //= b
            target.append(e)
        if len(bases)<=4 and rem == 1 and all((e - v) % 12 == 0 for e, v in zip(target, origin)):
            try:
                for order in (3,4):
                    characters(primes,residue,offset,bases,order)
            except ValueError:
                continue
            return offset, prime, bases, primes
    return None


def report(k):
    _, nodes, paths = tables(read_tree(31, k))
    def visit(index):
        residue, modulus = paths[index]
        found = cut(residue, modulus)
        if found is not None:
            offset, fresh, bases, primes = found
            print("twelfth", index, modulus, residue, offset, fresh, bases)
            for order in (3, 4):
                print(order, characters(primes, residue, offset, bases, order))
            return
        children = [ref - 1 for ref in nodes[index][1] if ref > 0]
        print("node", index, modulus, residue, nodes[index][0], children)
        for child in children:
            visit(child)
    visit(0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("offsets", type=int, nargs="+")
    for k in parser.parse_args().offsets:
        report(k)
