"""Generate node-local fast support certificates with shared static columns."""
import argparse
from math import gcd, prod

from emit_dual_tree_lean import FC, PRIMES, array, crt_extend, read_tree, tables


def node_data(index, leaves, nodes, paths):
    q, refs, auto = nodes[index]
    R, D = paths[index]
    compact, local, lookup = [], [], {}
    for h, ref in enumerate(refs):
        if ref >= 0:
            compact.append(min(ref, 1))
            continue
        leaf = leaves[-1-ref]
        d, fresh, weights, H, M, base, bound = leaf
        t, m = crt_extend(R, D, q, -h)
        support = tuple([a for a in PRIMES if a <= d and (t+d)%a == 0]+[fresh])
        assert prod(support) == gcd(m,t+d)
        key = (ref, support)
        if key not in lookup:
            lookup[key] = len(local)
            w = ','.join(f'({a},{b})' for a,b in weights)
            s = ','.join(str(b) for b in support)
            local.append(f'  (⟨{d},{fresh},[{w}],{H},{M},{base},{bound}⟩,[{s}])')
        compact.append(-1-lookup[key])
    return [f'private def leaves{index} : Array FastShard.Template := #[',
            ',\n'.join(local)+']',
            f'private def v{index} : TreeVerifier.Node := ⟨{q},{array(compact)},{array(auto)}⟩']


def emit(k, sample=None, group_size=6):
    leaves, nodes, paths = tables(read_tree(31,k))
    order = list(reversed(range(len(nodes)))) if sample is None else [sample]
    modules, where = [], {}
    for start in range(0, len(order), group_size):
        chunk = order[start:start+group_size]
        module = f'E889Fast31K{k}' + (f'B{start//group_size}' if sample is None else f'Test{sample}')
        where.update(dict.fromkeys(chunk,module))
        imports = {where[a-1] for i in chunk for a in nodes[i][1] if a>0}
        ns = f'Erdos889.FastSharded.K{k}'
        text = ['import E889FastShard','import E889PreparedTables',
                *('import '+a for a in sorted(imports-{module})), '',
                f'/-! CRT exclusions using sparse prime support for the first hit at offset {k}. -/',
                f'namespace {ns}','open ResidueBranches',
                'set_option maxHeartbeats 0','set_option maxRecDepth 65536','']
        for i in chunk:
            q, refs, auto = nodes[i]
            R,D = paths[i]
            pos = [a-1 for a in refs if a>0]
            known = '['+','.join(str(paths[a][0]) for a in pos)+']'
            text.extend(node_data(i,leaves,nodes,paths))
            text.extend([f'theorem closes{i} : EmptyClass {D} {R} := by',
                         f'  apply FastShard.node_sound PreparedTables.trusted leaves{i} v{i} (known := {known})'])
            if pos:
                text.append(f'  · change ∀ T ∈ {known}, EmptyClass {D*q} T')
                term = 'by simp'
                for a in reversed(pos):
                    term = f'List.forall_mem_cons.mpr ⟨closes{a}, {term}⟩'
                text.append('    exact '+term)
            else:
                text.append('  · simp')
            text.extend(['  · decide +kernel',''])
        text.extend([f'end {ns}', f'#print axioms {ns}.closes{chunk[-1]}',''])
        (FC/(module+'.lean')).write_bytes('\n'.join(text).encode())
        modules.append(module)
    return modules


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('offsets',type=int,nargs='+')
    args.add_argument('--sample',type=int)
    args.add_argument('--group-size',type=int,default=6)
    opts = args.parse_args()
    for k in opts.offsets:
        print(' '.join(emit(k,opts.sample,opts.group_size)))
