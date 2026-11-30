"""Search for seeds with more excess than Xu's triangle.

A core is a connected graph C of maximum degree 3 with a root r of degree
at most 2.  Hang a binary tree of height h on every missing edge of a vertex
(one fewer at the root, which keeps an edge for its parent).  As h grows,
each tree's response tends to 1/sqrt 2 for both signs, and x of the padded
core tends to

    x(C) = min over switching classes s of (g_+ + g_-) / sqrt 2,
    g_e = [(2 sqrt 2 I - e A_s - D / sqrt 2)^{-1}]_rr,

where D is the diagonal matrix of missing edges.  A class with a matrix
that is not positive definite is skipped.  A lone vertex gives x = 1 (an
infinite binary tree) and Xu's triangle gives 32/31.

Reads graph6 (e.g. `geng -cq -D3 k`), scans every core and root in floating
point, and prints the largest x(C) with its cores, recomputed exactly.

    geng -cq -D3 9 | python3 padded_cores.py
"""
import itertools
import sys

import numpy as np

from bilu_linial_census import parse_graph6
from xu_seed_response import QSqrt2, RHO, SQRT2


def switching_classes(n, edges):
    """Sign vectors, one per switching class: +1 on a spanning tree, every choice elsewhere."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    seen, stack, tree = {0}, [0], set()
    while stack:
        u = stack.pop()
        for v, i in adj[u]:
            if v not in seen:
                seen.add(v)
                tree.add(i)
                stack.append(v)
    rest = [i for i in range(len(edges)) if i not in tree]
    for choice in itertools.product((1, -1), repeat=len(rest)):
        signs = [1] * len(edges)
        for i, s in zip(rest, choice):
            signs[i] = s
        yield signs


def missing(n, edges, root):
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return [3 - deg[v] - (v == root) for v in range(n)]


def x_float(n, edges, root, classes):
    d = np.array(missing(n, edges, root), dtype=float)
    base = 2 * np.sqrt(2) * np.eye(n) - np.diag(d) / np.sqrt(2)
    A = np.zeros((len(classes), n, n))
    for c, signs in enumerate(classes):
        for (u, v), s in zip(edges, signs):
            A[c, u, v] = A[c, v, u] = s
    K = [base[None] - e * A for e in (1, -1)]
    ok = np.ones(len(classes), dtype=bool)
    for k in K:
        ok &= np.linalg.eigvalsh(k)[:, 0] > 1e-9
    if not ok.any():
        return np.inf
    g = [np.linalg.inv(k[ok])[:, root, root] for k in K]
    return float(((g[0] + g[1]) / np.sqrt(2)).min())


def root_inverse(K, root):
    """(K^{-1})_rr if K is positive definite, else None (LDL^T with the root eliminated last)."""
    n = len(K)
    order = [v for v in range(n) if v != root] + [root]
    M = [[K[i][j] for j in order] for i in order]
    for p in range(n):
        if not M[p][p].positive():
            return None
        for i in range(p + 1, n):
            f = M[i][p] / M[p][p]
            for j in range(p + 1, n):
                M[i][j] = M[i][j] - f * M[p][j]
    return 1 / M[n - 1][n - 1]


def x_exact(n, edges, root):
    d = missing(n, edges, root)
    best = None
    for signs in switching_classes(n, edges):
        g = []
        for e in (1, -1):
            K = [[QSqrt2(0) for _ in range(n)] for _ in range(n)]
            for v in range(n):
                K[v][v] = RHO - QSqrt2(d[v]) / SQRT2
            for (u, v), s in zip(edges, signs):
                K[u][v] = K[v][u] = QSqrt2(-e * s)
            g.append(root_inverse(K, root))
        if None in g:
            continue
        x = (g[0] + g[1]) / SQRT2
        if best is None or (best - x).positive():
            best = x
    return best


def main():
    best, holders, cores = -1.0, [], 0
    for line in sys.stdin:
        g6 = line.strip()
        if not g6:
            continue
        n, edges = parse_graph6(g6)
        classes = list(switching_classes(n, edges))
        deg = missing(n, edges, -1)
        for root in range(n):
            if deg[root] < 1:
                continue
            cores += 1
            x = x_float(n, edges, root, classes)
            if x > best + 1e-9:
                best, holders = x, [(g6, root)]
            elif x > best - 1e-9:
                holders.append((g6, root))
    print(f"rooted cores {cores}, largest x {best:.9f}, attained by {len(holders)}")
    for g6, root in holders[:5]:
        n, edges = parse_graph6(g6)
        x = x_exact(n, edges, root)
        if x is None:
            print(f"  {g6} root {root}: every switching class is skipped")
        else:
            print(f"  {g6} root {root}: x = {x.a}" + ("" if x.b == 0 else f" + {x.b} sqrt 2"))


if __name__ == "__main__":
    main()
