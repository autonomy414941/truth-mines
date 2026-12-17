#!/usr/bin/env python3
"""Parallel graceful-labeling farm over tree streams.

Modes:
  geng   -- stream unlabeled trees from `geng` (graph6), optional res/mod slice
  random -- generate compact max-degree-3 trees from fixed degree sequences

Each tree is solved with the exact backtracker under a node cap.
Results (one JSON line per tree) go to stdout / --out file:
  {id, n, edges, status: SAT|UNSAT|UNKNOWN, nodes, diam, n3, seconds}
Labelings for SAT instances are verified by the C solver internally and
spot-checked here for a sample.
"""
import argparse
import heapq
import json
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import random
import subprocess
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graceful import check_labeling

BACKTRACK = os.path.join(HERE,'backtrack')
ANNEAL = os.path.join(HERE,'anneal')


def decode_graph6(s):
    data = [ord(c) - 63 for c in s.strip()]
    n = data[0]
    assert n < 63, 'graph6 large-n header not handled'
    bits = []
    for v in data[1:]:
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    edges = []
    idx = 0
    for j in range(n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, edges


def diameter(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def bfs(s):
        dist = [-1] * n
        dist[s] = 0
        q = [s]
        for x in q:
            for w in adj[x]:
                if dist[w] < 0:
                    dist[w] = dist[x] + 1
                    q.append(w)
        far = max(range(n), key=lambda i: dist[i])
        return far, dist[far]
    a, _ = bfs(0)
    _, d = bfs(a)
    return d


def run_solver(args, inp, timeout):
    try:
        out = subprocess.run(args, input=inp, capture_output=True, text=True,
                             timeout=timeout)
        return out.stdout.strip().splitlines()
    except subprocess.TimeoutExpired:
        return ['TIMEOUT']


def parse_result(lines, n, edges):
    if not lines:
        return 'ERROR', None
    head = lines[0].split()
    status = head[0]
    nodes = None
    if status == 'SAT':
        labeling = [int(x) for x in lines[1].split()]
        if not check_labeling(n, edges, labeling):
            return 'BADLABEL', None
        for ln in lines[2:]:
            if ln.startswith('nodes'):
                nodes = int(ln.split()[1])
    else:
        for tok_i, tok in enumerate(head):
            if tok == 'nodes' and tok_i + 1 < len(head):
                nodes = int(head[tok_i + 1])
    return status, nodes


def solve_one(task):
    tid, n, edges, nodecap, tcap = task
    inp = f"{n}\n" + "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    t0 = time.time()
    # Portfolio: randomized-restart backtracker, annealer, deterministic
    # backtracker with node cap. tcap is split across stages.
    stages = [
        ('bt-restart', [BACKTRACK, str(max(1.0, tcap * 0.4)), '0', '101']),
        ('anneal', [ANNEAL, str(max(1.0, tcap * 0.3)), '7']),
        ('bt-det', [BACKTRACK, str(max(1.0, tcap * 0.5)), str(nodecap)]),
    ]
    status, nodes, solver = 'UNKNOWN', None, None
    for name, args in stages:
        stage_budget = float(args[1])
        lines = run_solver(args, inp, stage_budget + 20)
        st, nd = parse_result(lines, n, edges)
        nodes = nd if nd is not None else nodes
        if st in ('SAT', 'UNSAT'):
            status, solver = st, name
            break
        if st == 'BADLABEL':
            status, solver = st, name
            break
    dt = time.time() - t0
    degs = [0] * n
    for u, v in edges:
        degs[u] += 1
        degs[v] += 1
    rec = {'id': tid, 'n': n, 'status': status, 'solver': solver, 'nodes': nodes,
           'diam': diameter(n, edges), 'n3': sum(1 for d in degs if d == 3),
           'n2': sum(1 for d in degs if d == 2), 'seconds': round(dt, 3)}
    if status != 'SAT':
        rec['edges'] = edges
    return rec


def geng_stream(n, maxdeg, res, mod, limit):
    cmd = ['geng', '-cq', f'-D{maxdeg}', str(n), f'{n-1}:{n-1}']
    if mod > 1:
        cmd.append(f'{res}/{mod}')
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
    cnt = 0
    for line in proc.stdout:
        g6 = line.strip()
        if not g6:
            continue
        nn, edges = decode_graph6(g6)
        yield (g6, nn, edges)
        cnt += 1
        if limit and cnt >= limit:
            break
    proc.terminate()


def prufer_with_degrees(deg, rng):
    n = len(deg)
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


def random_stream(n, count, seed, min_diam, max_diam, n2frac, deg4=False):
    """Random trees with degrees in {1,2,3} (or {1,2,3,4}), branchy."""
    rng = random.Random(seed)
    produced = 0
    tries = 0
    while produced < count and tries < count * 80:
        tries += 1
        if deg4:
            # n1 = 2 + n3 + 2*n4 ; n2 = n - 2 - 2*n3 - 3*n4 >= 0
            n4 = rng.randrange(0, max(2, n // 6))
            n3 = rng.randrange(0, max(2, (n - 2 - 3 * n4) // 2 + 1))
            n2 = n - 2 - 2 * n3 - 3 * n4
            if n2 < 0 or n2 > n * n2frac + 2:
                continue
            n1 = 2 + n3 + 2 * n4
            if n1 + n2 + n3 + n4 != n or n3 + n4 < 1:
                continue
            deg = [4] * n4 + [3] * n3 + [2] * n2 + [1] * n1
        else:
            # n1 leaves, n2 deg-2, n3 deg-3 ; n1 = n3 + 2
            n2 = rng.randrange(0, max(1, int(n * n2frac)) + 1)
            n3 = (n - 2 - n2) // 2
            if n3 < 1:
                continue
            n1 = n - n2 - n3
            if n1 != n3 + 2:
                continue
            deg = [3] * n3 + [2] * n2 + [1] * n1
        rng.shuffle(deg)
        edges = prufer_with_degrees(deg, rng)
        dm = diameter(n, edges)
        if dm < min_diam or dm > max_diam:
            continue
        produced += 1
        yield (f'r{n}_{seed}_{produced}', n, edges)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['geng', 'random'])
    ap.add_argument('--n', type=int, required=True)
    ap.add_argument('--maxdeg', type=int, default=3)
    ap.add_argument('--res', type=int, default=0)
    ap.add_argument('--mod', type=int, default=1)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--count', type=int, default=1000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--nodecap', type=int, default=2000000)
    ap.add_argument('--tcap', type=float, default=20.0)
    ap.add_argument('--workers', type=int, default=14)
    ap.add_argument('--min-diam', type=int, default=6)
    ap.add_argument('--max-diam', type=int, default=1000)
    ap.add_argument('--n2frac', type=float, default=0.25)
    ap.add_argument('--deg4', action='store_true')
    ap.add_argument('--out', required=True)
    args = ap.parse_args()

    if args.mode == 'geng':
        stream = geng_stream(args.n, args.maxdeg, args.res, args.mod, args.limit)
    else:
        stream = random_stream(args.n, args.count, args.seed, args.min_diam,
                               args.max_diam, args.n2frac, deg4=args.deg4)
    tasks = ((tid, n, edges, args.nodecap, args.tcap) for (tid, n, edges) in stream)
    counts = {}
    t0 = time.time()
    with open(args.out, 'a') as fh, Pool(args.workers) as pool:
        for i, rec in enumerate(pool.imap_unordered(solve_one, tasks, chunksize=16)):
            fh.write(json.dumps(rec) + '\n')
            counts[rec['status']] = counts.get(rec['status'], 0) + 1
            if (i + 1) % 2000 == 0:
                fh.flush()
                print(f"[{time.time()-t0:7.1f}s] {i+1} trees {counts}", flush=True)
    print(f"DONE {time.time()-t0:.1f}s {counts}")


if __name__ == '__main__':
    main()
