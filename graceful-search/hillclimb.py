#!/usr/bin/env python3
"""Hill-climb over max-degree-3 trees minimizing the number of graceful
labelings (counted up to complement, with caps). A tree with exact count 0
would disprove the graceful tree conjecture; ultra-low counts are the most
promising escalation candidates.

Usage: hillclimb.py N SEED SECONDS OUT.jsonl [START.jsonl]
Moves: subtree prune-and-regraft (SPR) and leaf moves, keeping max degree
<= 3 and fixed n. Simulated annealing on score = capped_count + nodes/1e7.
Logs every new best tree as {n, edges, count, kind, nodes, secs}.
"""
import json
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import math
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

BACKTRACK = os.path.join(HERE,'backtrack')
LABELCAP = 300
NODECAP = 2_000_000


def count_labelings(n, edges, budget=3.0):
    inp = f"{n}\n" + "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    try:
        out = subprocess.run([BACKTRACK, str(budget), str(NODECAP), '0', str(LABELCAP)],
                             input=inp, capture_output=True, text=True, timeout=budget + 10)
        parts = out.stdout.strip().split()
        # COUNT k kind nodes N
        return int(parts[1]), parts[2], int(parts[4])
    except Exception:
        return LABELCAP, 'partial', NODECAP


CANDIDATES = []  # trees where no labeling was found by any quick method


def quick_find(n, edges, budget=1.0):
    """Restart-mode SAT search; True if a labeling is found."""
    inp = f"{n}\n" + "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    try:
        out = subprocess.run([BACKTRACK, str(budget), '0', '777'],
                             input=inp, capture_output=True, text=True, timeout=budget + 10)
        return out.stdout.startswith('SAT')
    except Exception:
        return False


def score(n, edges):
    c, kind, nodes = count_labelings(n, edges)
    if kind == 'partial':
        # Deterministic counter exhausted its node cap with few labelings:
        # scarcity may be an artifact of edge order. Validate: if a labeling
        # is quickly found by randomized restarts, treat as mid-scarcity.
        if quick_find(n, edges):
            return 280.0, c, 'partial-found', nodes
        CANDIDATES.append({'n': n, 'edges': edges, 'count_partial': c, 'nodes': nodes})
        return float(c), c, 'partial-unfound', nodes
    if kind == 'capped':
        # Among trees with >= LABELCAP labelings, prefer those taking more
        # search nodes to accumulate them (relatively scarcer).
        return c - nodes / 1e7, c, kind, nodes
    return float(c), c, kind, nodes


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for (u, v) in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def spr_move(n, edges, rng):
    adj = adjacency(n, edges)
    deg = [len(a) for a in adj]
    # pick a random edge to cut
    ei = rng.randrange(len(edges))
    (a, b) = edges[ei]
    # component of b after removing (a,b)
    comp = set()
    stack = [b]
    comp.add(b)
    while stack:
        x = stack.pop()
        for w in adj[x]:
            if w not in comp and not (x == b and w == a) and not (x == a and w == b):
                if x == b and w == a:
                    continue
                comp.add(w)
                stack.append(w)
    if len(comp) == n or len(comp) == 0:
        return edges
    rest = [v for v in range(n) if v not in comp]
    # reattach: root of subtree (b) to a vertex in rest with spare degree.
    # deg of b within subtree is deg[b]-1; after reattach deg[b] unchanged.
    targets = [v for v in rest if deg[v] < 3]
    if not targets:
        return edges
    t = rng.choice(targets)
    new_edges = [e for j, e in enumerate(edges) if j != ei]
    new_edges.append((min(b, t), max(b, t)))
    return new_edges


def random_tree(n, rng):
    # degree-sequence Prufer with max branching
    import heapq
    while True:
        n2 = rng.randrange(0, 5)
        n3 = (n - 2 - n2) // 2
        if n3 < 1:
            continue
        n1 = n - n2 - n3
        if n1 != n3 + 2:
            continue
        deg = [3] * n3 + [2] * n2 + [1] * n1
        rng.shuffle(deg)
        seq = []
        for v, d in enumerate(deg):
            seq.extend([v] * (d - 1))
        rng.shuffle(seq)
        d = deg[:]
        leaves = [i for i in range(n) if d[i] == 1]
        heapq.heapify(leaves)
        edges = []
        for x in seq:
            leaf = heapq.heappop(leaves)
            edges.append((min(leaf, x), max(leaf, x)))
            d[leaf] -= 1
            d[x] -= 1
            if d[x] == 1:
                heapq.heappush(leaves, x)
        a = heapq.heappop(leaves)
        b = heapq.heappop(leaves)
        edges.append((min(a, b), max(a, b)))
        return edges


def main():
    n = int(sys.argv[1])
    seed = int(sys.argv[2])
    seconds = float(sys.argv[3])
    out_path = sys.argv[4]
    rng = random.Random(seed)
    edges = random_tree(n, rng)
    cur, c, kind, nodes = score(n, edges)
    best = cur
    best_rec = {'n': n, 'edges': edges, 'count': c, 'kind': kind, 'nodes': nodes, 'seed': seed}
    t0 = time.time()
    deadline = t0 + seconds
    iters = 0
    with open(out_path, 'a') as fh:
        fh.write(json.dumps(best_rec) + '\n')
        fh.flush()
        while time.time() < deadline:
            iters += 1
            frac = (time.time() - t0) / seconds
            temp = 30.0 * (1 - frac) + 0.5
            cand = spr_move(n, edges, rng)
            if sorted(cand) == sorted(edges):
                continue
            s, c2, kind2, nodes2 = score(n, cand)
            if s <= cur or rng.random() < math.exp(-(s - cur) / temp):
                edges, cur = cand, s
                if s < best:
                    best = s
                    rec = {'n': n, 'edges': cand, 'count': c2, 'kind': kind2,
                           'nodes': nodes2, 'seed': seed, 'iter': iters,
                           'elapsed': round(time.time() - t0, 1)}
                    fh.write(json.dumps(rec) + '\n')
                    fh.flush()
                    print(f"seed{seed} iter{iters} t={time.time()-t0:.0f}s count={c2} {kind2} nodes={nodes2}", flush=True)
                    if c2 == 0 and kind2 == 'exact':
                        print(f"COUNTEREXAMPLE FOUND seed={seed} n={n}", flush=True)
                        fh.write(json.dumps({'COUNTEREXAMPLE': True, **rec}) + '\n')
                        fh.flush()
                        return
            if iters % 200 == 0 and rng.random() < 0.3:
                # diversification restart from a fresh random tree sometimes
                edges = random_tree(n, rng)
                cur, _, _, _ = score(n, edges)
    with open(out_path + '.cand', 'a') as fh:
        for rec in CANDIDATES:
            rec = dict(rec)
            rec['seed'] = seed
            fh.write(json.dumps(rec) + '\n')
    print(f"seed{seed} done iters={iters} best={best} candidates={len(CANDIDATES)}")


if __name__ == '__main__':
    main()
