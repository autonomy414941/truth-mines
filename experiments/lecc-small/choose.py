#!/usr/bin/env python3
"""Exact f-choosability of a graph by the admissible-colour-class recursion.

A list assignment L with |L(v)| = f(v) is bad iff it has no proper L-colouring.
For a colour c let I = {v : c in L(v)}.  If some maximal independent J of H[I]
leaves (H - J, f - 1_{I \\ J}) choosable, colour J with c and finish, so in a bad
assignment every colour class is *admissible*: no such J exists.  Hence
(H, f) is choosable iff every multiset of admissible classes that covers each
vertex exactly f(v) times admits a proper colouring (each vertex picks one of
its classes; vertices picking the same class instance are independent).

Exact WLOG prunings: if every H - v is f-choosable, each colour class of a bad
assignment induces a subgraph with no isolated vertex; and disjoint classes can
be merged, so classes may be taken pairwise intersecting.

Usage: choose.py g6 [k]   (tests L(G) with constant k, default max degree)
"""
import sys, time
from functools import lru_cache
import networkx as nx

sys.setrecursionlimit(100000)

def popc(x): return bin(x).count('1')

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

class Solver:
    def __init__(self, adj):
        self.adj = adj
        self.N = len(adj)
        self.memo = {}
        self.calls = 0

    def reduce(self, S, f):
        adj = self.adj
        changed = True
        while changed:
            changed = False
            for v in bits(S):
                if f[v] <= 0:
                    return None, f
                if f[v] > popc(adj[v] & S):
                    S &= ~(1 << v)
                    changed = True
        return S, f

    def components(self, S):
        adj = self.adj
        comps = []
        rest = S
        while rest:
            v = (rest & -rest).bit_length() - 1
            comp = 1 << v
            frontier = comp
            while frontier:
                nb = 0
                for u in bits(frontier):
                    nb |= adj[u]
                nb &= rest & ~comp
                comp |= nb
                frontier = nb
            comps.append(comp)
            rest &= ~comp
        return comps

    def choosable(self, S, f):
        S, f = self.reduce(S, f)
        if S is None:
            return False
        if S == 0:
            return True
        for C in self.components(S):
            key = (C, tuple(f[v] for v in bits(C)))
            r = self.memo.get(key)
            if r is None:
                r = self.conn(C, f)
                self.memo[key] = r
            if not r:
                return False
        return True

    def maximal_indep(self, I):
        """All maximal independent sets of H[I]."""
        adj = self.adj
        out = []
        def rec(R, P, X):
            # R chosen, P candidates, X excluded (for maximality)
            if P == 0:
                if X == 0:
                    out.append(R)
                return
            # pivot on lowest vertex of P
            v = (P & -P).bit_length() - 1
            # branch: include v
            rec(R | (1 << v), P & ~adj[v] & ~(1 << v), X & ~adj[v])
            # branch: exclude v (must later include a neighbour of v for maximality)
            rec(R, P & ~(1 << v), X | (1 << v))
        rec(0, I, 0)
        return out

    def conn(self, S, f):
        self.calls += 1
        adj = self.adj
        # quick fail: two adjacent vertices with f = 1
        ones = 0
        for v in bits(S):
            if f[v] == 1:
                if adj[v] & ones:
                    return False
                ones |= 1 << v
        verts = list(bits(S))
        n = len(verts)
        # criticality: if some H - v is not f-choosable, neither is H.  Otherwise a
        # bad L has every colour of L(v) in some neighbour's list, so each colour
        # class induces a subgraph without isolated vertices.
        for v in verts:
            if not self.choosable(S & ~(1 << v), f):
                return False
        # step 1: admissible classes
        adm = []
        for code in range(1, 1 << n):
            I = 0
            for i in range(n):
                if code >> i & 1:
                    I |= 1 << verts[i]
            if any(not (adj[v] & I) for v in bits(I)):
                continue
            ok = True  # admissible until a J refutes it
            for J in self.maximal_indep(I):
                f2 = list(f)
                for v in bits(I & ~J):
                    f2[v] -= 1
                if self.choosable(S & ~J, f2):
                    ok = False
                    break
            if ok:
                adm.append(I)
        # step 2: exact multiset covers
        return self.all_covers_colourable(S, f, adm)

    def all_covers_colourable(self, S, f, adm):
        verts = list(bits(S))
        bymin = {}
        for idx, C in enumerate(adm):
            m = (C & -C).bit_length() - 1
            bymin.setdefault(m, []).append(C)
        res = [True]
        dem = {v: f[v] for v in verts}
        chosen = []
        def rec(pos, start):
            if not res[0]:
                return
            while pos < len(verts) and dem[verts[pos]] == 0:
                pos += 1
                start = 0
            if pos == len(verts):
                if not self.colourable(chosen, S):
                    res[0] = False
                    self.bad = list(chosen)
                return
            v = verts[pos]
            cands = bymin.get(v, [])
            for i in range(start, len(cands)):
                C = cands[i]
                # disjoint classes can be merged into one colour (a colouring of the
                # merged assignment splits back), so WLOG classes pairwise intersect
                if any(not (C & D) for D in chosen):
                    continue
                if all(dem[u] > 0 for u in bits(C)):
                    for u in bits(C):
                        dem[u] -= 1
                    chosen.append(C)
                    rec(pos, i)
                    chosen.pop()
                    for u in bits(C):
                        dem[u] += 1
                    if not res[0]:
                        return
        rec(0, 0)
        return res[0]

    def colourable(self, classes, S):
        adj = self.adj
        verts = list(bits(S))
        opts = {v: [i for i, C in enumerate(classes) if C >> v & 1] for v in verts}
        used = [0] * len(classes)  # vertices assigned to each class instance
        order = sorted(verts, key=lambda v: len(opts[v]))
        def rec(k):
            if k == len(order):
                return True
            v = order[k]
            for i in opts[v]:
                if not (used[i] & adj[v]):
                    used[i] |= 1 << v
                    if rec(k + 1):
                        return True
                    used[i] &= ~(1 << v)
            return False
        return rec(0)


def line_graph_adj(G):
    E = sorted((min(u, v), max(u, v)) for u, v in G.edges())
    N = len(E)
    adj = [0] * N
    for i in range(N):
        for j in range(N):
            if i != j and set(E[i]) & set(E[j]):
                adj[i] |= 1 << j
    return E, adj


if __name__ == '__main__':
    g6 = sys.argv[1]
    G = nx.from_graph6_bytes(g6.encode())
    k = int(sys.argv[2]) if len(sys.argv) > 2 else max(d for _, d in G.degree())
    E, adj = line_graph_adj(G)
    sol = Solver(adj)
    t0 = time.time()
    N = len(adj)
    r = sol.choosable((1 << N) - 1, [k] * N)
    print(g6, 'k=%d' % k, 'CHOOSABLE' if r else 'NOT_CHOOSABLE',
          'subproblems=%d' % sol.calls, '%.1fs' % (time.time() - t0), flush=True)
    if not r and hasattr(sol, 'bad'):
        print('bad classes:', [[E[v] for v in bits(C)] for C in sol.bad])
