"""Emit small independent kernel proof obligations for the p=31 CRT trees."""
import argparse

from emit_dual_tree_lean import FC, array, read_tree, tables


def node_text(index, leaves, nodes, paths):
    q, refs, auto = nodes[index]
    R, D = paths[index]
    local = list(dict.fromkeys(-1-a for a in refs if a < 0))
    positive = [a-1 for a in refs if a > 0]
    lookup = {a: j for j, a in enumerate(local)}
    compact = [-1-lookup[-1-a] if a < 0 else min(a, 1) for a in refs]
    definitions = []
    for a in local:
        d, fresh, weights, H, M, base, bound = leaves[a]
        w = ','.join(f'({x},{y})' for x, y in weights)
        definitions.append(f'  ⟨{d},{fresh},[{w}],{H},{M},{base},{bound}⟩')
    known = '['+','.join(str(paths[j][0]) for j in positive)+']'
    out = [f'private def leaves{index} : Array TreeVerifier.Leaf := #[',
           ',\n'.join(definitions)+']',
           f'private def v{index} : TreeVerifier.Node := ⟨{q},{array(compact)},{array(auto)}⟩',
           f'theorem closes{index} : EmptyClass {D} {R} := by',
           f'  apply TreeShard.node_sound PreparedTables.trusted leaves{index} v{index} (known := {known})']
    if not positive:
        out.append('  · simp')
    else:
        out.append(f'  · change ∀ T ∈ {known}, EmptyClass {D*q} T')
        term = 'by simp'
        for j in reversed(positive):
            term = f'List.forall_mem_cons.mpr ⟨closes{j}, {term}⟩'
        out.append('    exact '+term)
    out.extend(['  · decide +kernel',''])
    return out


def emit(k, group_size, sample=None):
    leaves, nodes, paths = tables(read_tree(31,k))
    if group_size <= 0:
        raise ValueError('group size must be positive')
    order = list(reversed(range(len(nodes)))) if sample is None else [sample % len(nodes)]
    if sample is not None and any(a>0 for a in nodes[order[0]][1]):
        raise ValueError('a standalone sample requires a terminal node')
    where = {}
    prefix = f'E889Shard31K{k}'
    modules = []
    for start in range(0, len(order), group_size):
        indices = order[start:start+group_size]
        module = prefix+(f'Test{indices[0]}' if sample is not None else f'B{start//group_size}')
        for index in indices:
            where[index] = module
        required = {where[j-1] for index in indices for j in nodes[index][1] if j>0}
        imports = ['E889TreeShard', 'E889PreparedTables', *sorted(required-{module})]
        ns = f'Erdos889.Sharded.K{k}'
        text = [*(f'import {name}' for name in imports), '',
                f'/-! CRT residue exclusions for the first hit of 31 at offset {k}. -/',
                f'namespace {ns}',
                'open ResidueBranches', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 65536','']
        for index in indices:
            text.extend(node_text(index,leaves,nodes,paths))
        text.extend([f'end {ns}', f'#print axioms {ns}.closes{indices[-1]}',''])
        (FC/(module+'.lean')).write_bytes('\n'.join(text).encode())
        modules.append(module)
    return modules


def write_wrapper(k, final_module):
    _, _, paths = tables(read_tree(31,k))
    R, D = paths[0]
    name = f'Erdos889.TreeVerifier.K{k}'
    text = [f'import {final_module}', '',
            f'/-! Verified exclusion for the first hit of 31 at offset {k}. -/',
            f'namespace {name}', '',
            f'theorem closed : ResidueBranches.EmptyClass {D} {R} :=',
            f'  @Sharded.K{k}.closes0', '', f'end {name}', f'#print axioms {name}.closed','']
    (FC/f'E889Proof31K{k}.lean').write_bytes('\n'.join(text).encode())


if __name__ == '__main__':
    arg = argparse.ArgumentParser()
    arg.add_argument('offsets', type=int, nargs='+')
    arg.add_argument('--group-size', type=int, default=6)
    arg.add_argument('--sample', type=int, help='emit a single terminal node')
    arg.add_argument('--wrapper', action='store_true', help='also write the standard offset theorem')
    opts = arg.parse_args()
    for k in opts.offsets:
        modules = emit(k, opts.group_size, opts.sample)
        if opts.wrapper:
            if opts.sample is not None:
                arg.error('--wrapper requires the complete tree')
            write_wrapper(k, modules[-1])
        print(' '.join(modules), flush=True)
