#!/usr/bin/env python3
"""Grow hard seed trees (from farm JSONL non-SAT records) to larger sizes by
attaching random small branches at leaves / degree-2 vertices, keeping
max degree <= 3. Output: JSONL of {id, n, edges} tasks for escalation."""
import json
import random
import sys


def grow_tree(n, edges, target, rng):
    adj = [[] for _ in range(target + 5)]
    deg = [0] * (target + 5)
    elist = list(edges)
    for (u, v) in edges:
        adj[u].append(v)
        adj[v].append(u)
        deg[u] += 1
        deg[v] += 1
    cur = n
    while cur < target:
        # candidates: vertices with degree < 3 (prefer leaves and deg-2)
        cands = [v for v in range(cur) if deg[v] < 3]
        if not cands:
            break
        leaves = [v for v in cands if deg[v] == 1]
        v = rng.choice(leaves) if (leaves and rng.random() < 0.7) else rng.choice(cands)
        # attach a random small path/branch of length 1..3
        length = rng.choice([1, 1, 2, 2, 3])
        prev = v
        for _ in range(length):
            if cur >= target:
                break
            elist.append((min(prev, cur), max(prev, cur)))
            adj[prev].append(cur)
            adj[cur].append(prev)
            deg[prev] += 1
            deg[cur] += 1
            prev = cur
            cur += 1
            if rng.random() < 0.35 and cur < target:
                # side leaf to create branching
                elist.append((min(prev, cur), max(prev, cur)))
                adj[prev].append(cur)
                adj[cur].append(prev)
                deg[prev] += 1
                deg[cur] += 1
                cur += 1
    return cur, elist


def main():
    src, out = sys.argv[1], sys.argv[2]
    targets = [int(x) for x in sys.argv[3].split(',')]
    per_seed = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    seed0 = int(sys.argv[5]) if len(sys.argv) > 5 else 99
    seeds = []
    with open(src) as fh:
        for line in fh:
            r = json.loads(line)
            if r['status'] != 'SAT' and 'edges' in r:
                seeds.append(r)
    rng = random.Random(seed0)
    cnt = 0
    with open(out, 'w') as fh:
        for si, r in enumerate(seeds):
            for t in targets:
                for k in range(per_seed):
                    gn, ge = grow_tree(r['n'], [tuple(e) for e in r['edges']], t, rng)
                    fh.write(json.dumps({'id': f'grow{si}_t{t}_{k}', 'n': gn,
                                         'edges': ge, 'seed_id': r['id']}) + '\n')
                    cnt += 1
    print(f'grew {len(seeds)} seeds -> {cnt} trees')


if __name__ == '__main__':
    main()
