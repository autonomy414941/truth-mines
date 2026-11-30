"""Small instances of Xu's cubic construction and their smallest signed norm.

Xu (arXiv:2609.15591) builds a seed H_h from a triangle v0 v1 v2, a root o
joined to v0, and complete binary trees of height h hung from v1, v2 and o;
joins seeds into Q_j by binary joins; takes three copies of Q_j and a centre;
and closes the leaves of each seed in consecutive triples, each triple joined
to two new vertices.  Xu uses h = 62 and j = 61.  This script builds the
graph for small h and j and estimates s(G) = min over signings of ||A_s||:
exactly when the graph has at most 15 independent cycles, otherwise by local
search from random signings (an upper bound).

    python3 xu_small.py H J [RESTARTS]
"""
import itertools
import random
import sys

import numpy as np


class Builder:
    def __init__(self):
        self.n = 0
        self.edges = []

    def vertex(self):
        self.n += 1
        return self.n - 1

    def edge(self, u, v):
        self.edges.append((u, v))

    def tree(self, h, leaves):
        root = self.vertex()
        level = [root]
        for _ in range(h):
            nxt = []
            for u in level:
                for _ in range(2):
                    c = self.vertex()
                    self.edge(u, c)
                    nxt.append(c)
            level = nxt
        leaves.extend(level)
        return root

    def seed(self, h, seeds):
        v0, v1, v2, o = (self.vertex() for _ in range(4))
        self.edge(v0, v1); self.edge(v1, v2); self.edge(v0, v2); self.edge(o, v0)
        leaves = []
        for attach in (v1, v2, o):
            self.edge(attach, self.tree(h, leaves))
        seeds.append(leaves)
        return o

    def q(self, h, j, seeds):
        if j == 0:
            return self.seed(h, seeds)
        a = self.q(h, j - 1, seeds)
        b = self.q(h, j - 1, seeds)
        r = self.vertex()
        self.edge(r, a); self.edge(r, b)
        return r


def xu_graph(h, j):
    g = Builder()
    seeds = []
    roots = [g.q(h, j, seeds) for _ in range(3)]
    z = g.vertex()
    for r in roots:
        g.edge(z, r)
    for leaves in seeds:
        for k in range(0, len(leaves), 3):
            for _ in range(2):
                x = g.vertex()
                for leaf in leaves[k:k + 3]:
                    g.edge(x, leaf)
    deg = [0] * g.n
    for u, v in g.edges:
        deg[u] += 1; deg[v] += 1
    assert all(d == 3 for d in deg), "not cubic"
    return g.n, g.edges


def norm(n, edges, signs):
    A = np.zeros((n, n))
    for (u, v), s in zip(edges, signs):
        A[u, v] = A[v, u] = s
    ev = np.linalg.eigvalsh(A)
    return max(-ev[0], ev[-1])


def main():
    h, j = int(sys.argv[1]), int(sys.argv[2])
    restarts = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    n, edges = xu_graph(h, j)
    cycles = len(edges) - n + 1
    print(f"h={h} j={j} vertices {n} edges {len(edges)} independent cycles {cycles}")
    rng = random.Random(1)
    if cycles <= 15:
        # exact: fix a spanning tree to +1 and try all signs on the other edges
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i)); adj[v].append((u, i))
        seen, stack, tree = {0}, [0], set()
        while stack:
            u = stack.pop()
            for v, i in adj[u]:
                if v not in seen:
                    seen.add(v); tree.add(i); stack.append(v)
        rest = [i for i in range(len(edges)) if i not in tree]
        base = np.zeros((n, n))
        for i in tree:
            u, v = edges[i]; base[u, v] = base[v, u] = 1
        best = 1e9
        for chunk_start in range(0, 2 ** len(rest), 4096):
            combos = range(chunk_start, min(2 ** len(rest), chunk_start + 4096))
            batch = np.repeat(base[None], len(combos), axis=0)
            for c_i, c in enumerate(combos):
                for k, i in enumerate(rest):
                    u, v = edges[i]
                    s = -1.0 if (c >> k) & 1 else 1.0
                    batch[c_i, u, v] = batch[c_i, v, u] = s
            ev = np.linalg.eigvalsh(batch)
            best = min(best, float(np.min(np.maximum(-ev[:, 0], ev[:, -1]))))
        print(f"exact s(G) = {best:.9f}  vs 2*sqrt(2) = {2 * 2 ** 0.5:.9f}")
        return
    best = 1e9
    for _ in range(restarts):
        signs = [rng.choice((1, -1)) for _ in edges]
        cur = norm(n, edges, signs)
        improved = True
        while improved:
            improved = False
            order = list(range(len(edges)))
            rng.shuffle(order)
            for i in order:
                signs[i] = -signs[i]
                val = norm(n, edges, signs)
                if val < cur - 1e-12:
                    cur = val
                    improved = True
                else:
                    signs[i] = -signs[i]
        best = min(best, cur)
    print(f"local-search upper bound on s(G) = {best:.9f}  vs 2*sqrt(2) = {2 * 2 ** 0.5:.9f}")


if __name__ == "__main__":
    main()
