"""Shared utilities: Young diagrams, the Chow-Tiefenbruck corner formula,
max-flow, bipartite multigraph edge colouring (Koenig), and a tableau checker."""
from collections import defaultdict, deque


# ---------------------------------------------------------------- shapes
def two_part(a, b, p, q):
    """lambda = (a^p, b^q) as a list of row lengths."""
    assert a > b >= 1 and p >= 1 and q >= 1
    return [a] * p + [b] * q


def cells(lam):
    return [(i, j) for i, L in enumerate(lam) for j in range(L)]


def conj(lam):
    return [sum(1 for L in lam if L > j) for j in range(lam[0])] if lam else []


def corner_size(lam, i, j):
    return sum(max(0, L - j) for L in lam[i:])


def alpha_ct(lam, r):
    """Chow-Tiefenbruck Theorem 1: alpha_r = min_{i,j>=0} r(i+j) + |lam corner (i,j)|."""
    best = None
    for i in range(len(lam) + 1):
        for j in range(lam[0] + 1 if lam else 1):
            v = r * (i + j) + corner_size(lam, i, j)
            if best is None or v < best:
                best = v
    return best


def cds(lam, alpha=alpha_ct):
    """Chromatic difference sequence (nonzero part)."""
    N = sum(lam)
    out, prev, r = [], 0, 1
    while prev < N:
        cur = alpha(lam, r)
        out.append(cur - prev)
        prev, r = cur, r + 1
    return out


def alpha_two_part(a, b, p, q, k):
    """Closed form of alpha_k for (a^p, b^q) (six corner terms)."""
    return min(p * a + q * b, p * (a - b) + k * b, k * a, k * p + q * b,
               k * (p + b), k * (p + q))


def dominates(d, m):
    """True iff partition d dominates partition m (same total assumed)."""
    sd = sm = 0
    for i in range(max(len(d), len(m))):
        sd += d[i] if i < len(d) else 0
        sm += m[i] if i < len(m) else 0
        if sm > sd:
            return False
    return True


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest


# ---------------------------------------------------------------- max flow
class MaxFlow:
    """Dinic's algorithm on integer capacities."""

    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add(self, u, v, cap):
        self.g[u].append([v, cap, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
        return (u, len(self.g[u]) - 1)

    def flow_on(self, h):
        u, idx = h
        v, cap, rev = self.g[u][idx]
        return self.g[v][rev][1]

    def run(self, s, t):
        total = 0
        while True:
            level = [-1] * self.n
            level[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, cap, _ in self.g[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        dq.append(v)
            if level[t] < 0:
                return total
            it = [0] * self.n

            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(self.g[u]):
                    e = self.g[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        d = dfs(v, min(f, cap))
                        if d > 0:
                            e[1] -= d
                            self.g[v][rev][1] += d
                            return d
                    it[u] += 1
                return 0

            while True:
                f = dfs(s, float('inf'))
                if f == 0:
                    break
                total += f


def feasible_flow(n_nodes, arcs, s, t):
    """Integral s-t flow with lower/upper bounds on arcs (lo, hi may be equal).
    arcs: list of (u, v, lo, hi).  Adds arc t->s of infinite capacity and looks
    for a feasible circulation by the standard reduction.  Returns list of arc
    flows, or None if infeasible."""
    S, T = n_nodes, n_nodes + 1
    mf = MaxFlow(n_nodes + 2)
    excess = [0] * n_nodes
    handles = []
    for (u, v, lo, hi) in arcs:
        assert 0 <= lo <= hi
        handles.append(mf.add(u, v, hi - lo))
        excess[v] += lo
        excess[u] -= lo
    big = sum(hi for (_, _, _, hi) in arcs) + 1
    mf.add(t, s, big)
    need = 0
    for x in range(n_nodes):
        if excess[x] > 0:
            mf.add(S, x, excess[x])
            need += excess[x]
        elif excess[x] < 0:
            mf.add(x, T, -excess[x])
    if mf.run(S, T) != need:
        return None
    return [lo + mf.flow_on(h) for (u, v, lo, hi), h in zip(arcs, handles)]


def alpha_flow(lam, r):
    """Independent alpha_r: largest subgraph of B_lambda with max degree <= r
    (= largest r-edge-colourable subgraph, Koenig), by max flow."""
    nr, nc = len(lam), lam[0]
    s, t = nr + nc, nr + nc + 1
    mf = MaxFlow(nr + nc + 2)
    for i in range(nr):
        mf.add(s, i, r)
    for j in range(nc):
        mf.add(nr + j, t, r)
    for i, L in enumerate(lam):
        for j in range(L):
            mf.add(i, nr + j, 1)
    return mf.run(s, t)


# ---------------------------------------------------------------- edge colouring
def bipartite_edge_colouring(edges, ncol):
    """Proper edge colouring with colours 0..ncol-1 of a bipartite multigraph
    whose maximum degree is <= ncol (Koenig's theorem, alternating-path proof).
    edges: list of (u, v) with u in the left part and v in the right part,
    given as hashable labels ('L', x) / ('R', y) so the two sides never clash.
    Returns a list of colours, one per edge."""
    at = defaultdict(dict)          # vertex -> {colour: edge index}
    col = [None] * len(edges)
    for e, (u, v) in enumerate(edges):
        fu = next(c for c in range(ncol) if c not in at[u])
        fv = next(c for c in range(ncol) if c not in at[v])
        if fu not in at[v]:
            c = fu
        else:
            # swap fu/fv on the alternating path starting at v with colour fu;
            # in a bipartite graph this path cannot reach u.
            path, x, want = [], v, fu
            while want in at[x]:
                f = at[x][want]
                path.append(f)
                a_, b_ = edges[f]
                x = b_ if a_ == x else a_
                want = fv if want == fu else fu
            for f in path:
                a_, b_ = edges[f]
                del at[a_][col[f]]
                del at[b_][col[f]]
            for f in path:
                a_, b_ = edges[f]
                col[f] = fv if col[f] == fu else fu
                at[a_][col[f]] = f
                at[b_][col[f]] = f
            assert fu not in at[u] and fu not in at[v]
            c = fu
        col[e] = c
        at[u][c] = e
        at[v][c] = e
    return col


# ---------------------------------------------------------------- checker
def check_tableau(lam, T, mu):
    """T: dict (i,j) -> symbol.  Checks shape, rows, columns, and type mu.
    Returns (ok, message)."""
    if set(T) != set(cells(lam)):
        return False, "cells do not match shape"
    for i, L in enumerate(lam):
        row = [T[(i, j)] for j in range(L)]
        if len(set(row)) != L:
            return False, "repeat in row %d" % i
    for j, H in enumerate(conj(lam)):
        colm = [T[(i, j)] for i in range(H)]
        if len(set(colm)) != H:
            return False, "repeat in column %d" % j
    cnt = defaultdict(int)
    for v in T.values():
        cnt[v] += 1
    typ = sorted(cnt.values(), reverse=True)
    if typ != sorted([m for m in mu if m > 0], reverse=True):
        return False, "type %s != %s" % (typ, mu)
    return True, "ok"
