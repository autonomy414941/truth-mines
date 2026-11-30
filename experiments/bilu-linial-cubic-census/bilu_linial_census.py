"""Smallest signed spectral norm of every connected cubic graph of one order.

For a graph G and a signing s of its edges, A_s is the signed adjacency
matrix and ||A_s|| its largest absolute eigenvalue.  Switching the signs at
all edges of a vertex cut leaves the spectrum unchanged, so it suffices to
fix the edges of a spanning tree to +1 and try every sign on the other
edges.  The script computes

    s(G) = min over signings of ||A_s||

and checks the best signing exactly: ||A_s|| <= 2 sqrt 2 holds exactly when
8I - A_s^2 is positive semidefinite, and the check runs on integers.

A local search over signings first gives an upper bound u(G) >= s(G).  It
stops as soon as the bound is at most the largest s(G) found so far, since
such a graph cannot raise the maximum.  Only a graph whose bound stays above
it is searched in full, so the largest value is exact while most graphs need
a few dozen eigenvalue computations.  With --full every graph is searched in
full.

Reads graph6 lines (connected cubic graphs, e.g. `nauty-geng -cq -d3 -D3 n`)
on stdin and prints, per graph, the value found (s(G) itself when the full
search ran, otherwise an upper bound), whether the full search ran, whether the best signing passes the
exact check, and whether G is Ramanujan (every eigenvalue lies [-2 sqrt 2, 2 sqrt 2], apart from 3 and, for a bipartite graph, -3).
A summary goes to stderr.

    nauty-geng -cq -d3 -D3 12 | python3 bilu_linial_census.py
"""
import itertools
import random
import sys
from fractions import Fraction

import numpy as np

BOUND = 2 * 2 ** 0.5


def parse_graph6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    edges = []
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def spanning_tree_split(n, edges):
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    seen = [False] * n
    seen[0] = True
    stack = [0]
    tree = set()
    while stack:
        u = stack.pop()
        for v, idx in adj[u]:
            if not seen[v]:
                seen[v] = True
                tree.add(idx)
                stack.append(v)
    return [e for i, e in enumerate(edges) if i in tree], [e for i, e in enumerate(edges) if i not in tree]


def psd_exact(M):
    """Whether a symmetric integer matrix is positive semidefinite (exact LDL with pivoting on the diagonal)."""
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    alive = list(range(n))
    while alive:
        p = max(alive, key=lambda i: A[i][i])
        d = A[p][p]
        if d < 0:
            return False
        if d == 0:
            if any(A[p][j] != 0 for j in alive):
                return False
            alive.remove(p)
            continue
        alive.remove(p)
        for i in alive:
            f = A[i][p] / d
            if f:
                for j in alive:
                    A[i][j] -= f * A[p][j]
    return True


def signed(base, rest, signs):
    A = base.copy()
    for (u, v), x in zip(rest, signs):
        A[u, v] = A[v, u] = x
    return A


def matrix_norm(A):
    ev = np.linalg.eigvalsh(A)
    return max(-ev[0], ev[-1])


def local_search(base, rest, rng, stop_at, restarts=3):
    """Greedy sign flips from random signings; returns early once the norm is at most stop_at."""
    best, best_signs = float("inf"), None
    for _ in range(restarts):
        signs = [rng.choice((1.0, -1.0)) for _ in rest]
        cur = matrix_norm(signed(base, rest, signs))
        improved = True
        while improved:
            improved = False
            for i in rng.sample(range(len(rest)), len(rest)):
                signs[i] = -signs[i]
                val = matrix_norm(signed(base, rest, signs))
                if val < cur - 1e-12:
                    cur, improved = val, True
                    if cur <= stop_at:
                        return cur, signed(base, rest, signs)
                else:
                    signs[i] = -signs[i]
        if cur < best:
            best, best_signs = cur, list(signs)
    return best, signed(base, rest, best_signs)


def full_search(base, rest):
    best, best_matrix = float("inf"), None
    combos = list(itertools.product((1.0, -1.0), repeat=len(rest)))
    for start in range(0, len(combos), 4096):
        signs = np.array(combos[start:start + 4096])
        batch = np.repeat(base[None, :, :], len(signs), axis=0)
        for j, (u, v) in enumerate(rest):
            batch[:, u, v] = signs[:, j]
            batch[:, v, u] = signs[:, j]
        ev = np.linalg.eigvalsh(batch)
        norms = np.maximum(np.abs(ev[:, 0]), np.abs(ev[:, -1]))
        k = int(np.argmin(norms))
        if norms[k] < best:
            best, best_matrix = float(norms[k]), batch[k].copy()
    return best, best_matrix


def main():
    full_always = "--full" in sys.argv[1:]
    rng = random.Random(7)
    graphs = 0
    worst = 0.0
    worst_graph = None
    failures = 0
    ramanujan = 0
    full_runs = 0
    for line in sys.stdin:
        g6 = line.strip()
        if not g6 or g6.startswith(">"):
            continue
        n, edges = parse_graph6(g6)
        tree, rest = spanning_tree_split(n, edges)
        base = np.zeros((n, n))
        for u, v in tree:
            base[u, v] = base[v, u] = 1
        value, A = local_search(base, rest, rng, -1.0 if full_always else worst)
        exact = False
        if full_always or value > worst:
            value, A = full_search(base, rest)
            exact = True
            full_runs += 1
        A = A.astype(int)
        certified = psd_exact((8 * np.eye(n, dtype=int) - A @ A).tolist())
        unsigned = np.linalg.eigvalsh(np.abs(A).astype(float))
        nontrivial = unsigned[np.abs(np.abs(unsigned) - 3) > 1e-9]
        is_ram = bool(np.all(np.abs(nontrivial) <= BOUND + 1e-9))
        graphs += 1
        ramanujan += is_ram
        failures += not certified
        if exact and value > worst:
            worst, worst_graph = value, g6
        print(g6, f"{value:.9f}", int(exact), int(certified), int(is_ram))
    print(f"graphs {graphs} full_searches {full_runs} ramanujan {ramanujan} not_certified {failures} "
          f"largest_min_norm {worst:.9f} at {worst_graph} bound {BOUND:.9f}", file=sys.stderr)


if __name__ == "__main__":
    main()
