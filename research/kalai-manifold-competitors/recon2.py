"""Facet-ridge-graph reconstruction search, any dimension, incremental SAT.

Given a pure d-dim pseudomanifold S (facets of size k=d+1), enumerate every
pure complex K on the same facet index set whose facet-ridge graph is exactly
that of S, i.e. slot labelling with
  - one label per slot, distinct labels inside a facet,
  - across each dual edge the other d slots carry the same label set and the
    two opposite slots differ,
  - non-adjacent facets share at most d-1 labels (added lazily, CEGAR),
  - value precedence along a BFS slot order (canonical labelling).
S's own canonical labelling is blocked first; every further model is a
different K, checked for isomorphism with S via nauty.
"""
import sys, os, itertools, time
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import dual_graph, dreadnaut_canon, relabel
from pysat.solvers import Cadical153


def fvec(F):
    k = len(F[0])
    return tuple(len({c for f in F for c in itertools.combinations(f, j)}) for j in range(1, k + 1))


def links_ok(F):
    """Vertex links: pseudomanifold check (each ridge of link in exactly 2
    link facets) + connected + Euler characteristic of a (d-1)-sphere."""
    from collections import defaultdict
    k = len(F[0])
    link = defaultdict(list)
    for f in F:
        for i, v in enumerate(f):
            link[v].append(f[:i] + f[i + 1:])
    for v, L in link.items():
        cnt = defaultdict(int)
        for t in L:
            for j in range(len(t)):
                cnt[t[:j] + t[j + 1:]] += 1
        if any(c != 2 for c in cnt.values()):
            return False
        chi = 0
        for j in range(1, k):
            chi += (-1) ** (j - 1) * len({c for t in L for c in itertools.combinations(t, j)})
        dd = k - 2  # link dimension
        if chi != 1 + (-1) ** dd:
            return False
        # connectivity of link via shared ridges
        par = list(range(len(L)))
        def fd(a):
            while par[a] != a:
                par[a] = par[par[a]]; a = par[a]
            return a
        rid = defaultdict(list)
        for idx, t in enumerate(L):
            for j in range(len(t)):
                rid[t[:j] + t[j + 1:]].append(idx)
        for r, ids in rid.items():
            par[fd(ids[0])] = fd(ids[1])
        if len({fd(i) for i in range(len(L))}) != 1:
            return False
    return True


class Enc:
    def __init__(self, facets, N):
        self.F = facets
        self.m = m = len(facets)
        self.k = k = len(facets[0])
        self.N = N
        self.nb = nb = dual_graph(facets)
        self.nv = 0
        self.cl = []
        x = self.x = [[[self.var() for _ in range(N)] for _ in range(k)] for _ in range(m)]
        for u in range(m):
            for i in range(k):
                self.cl.append([x[u][i][l] for l in range(N)])
                # ladder AMO
                s = [self.var() for _ in range(N - 1)]
                for l in range(N - 1):
                    self.cl.append([-x[u][i][l], s[l]])
                    if l > 0:
                        self.cl.append([-s[l - 1], s[l]])
                        self.cl.append([-x[u][i][l], -s[l - 1]])
                self.cl.append([-x[u][i][N - 1], -s[N - 2]])
            for l in range(N):
                for i, j in itertools.combinations(range(k), 2):
                    self.cl.append([-x[u][i][l], -x[u][j][l]])
        z = self.z = [[self.var() for _ in range(N)] for _ in range(m)]
        for u in range(m):
            for l in range(N):
                self.cl.append([-z[u][l]] + [x[u][i][l] for i in range(k)])
                for i in range(k):
                    self.cl.append([-x[u][i][l], z[u][l]])
        self.adj = [set() for _ in range(m)]
        for u in range(m):
            for i in range(k):
                v, j = nb[u][i]
                self.adj[u].add(v)
                if (u, i) < (v, j):
                    us = [t for t in range(k) if t != i]
                    vs = [t for t in range(k) if t != j]
                    for l in range(N):
                        for a in us:
                            self.cl.append([-x[u][a][l]] + [x[v][b][l] for b in vs])
                        for b in vs:
                            self.cl.append([-x[v][b][l]] + [x[u][a][l] for a in us])
                        self.cl.append([-x[u][i][l], -x[v][j][l]])
        # BFS order + precedence
        order, seen = [], [False] * m
        dq = deque([0]); seen[0] = True
        while dq:
            u = dq.popleft(); order.append(u)
            for i in range(k):
                v, _ = nb[u][i]
                if not seen[v]:
                    seen[v] = True; dq.append(v)
        assert len(order) == m
        self.order = order
        for i in range(k):
            self.cl.append([x[0][i][i]])
        slots = [(u, i) for u in order for i in range(k)]
        self.slots = slots
        prev = None
        for (u, i) in slots:
            pre = [self.var() for _ in range(N)]
            for l in range(N):
                self.cl.append([-x[u][i][l], pre[l]])
                if prev is not None:
                    self.cl.append([-prev[l], pre[l]])
                    self.cl.append([-pre[l], prev[l], x[u][i][l]])
                    if l >= 1:
                        self.cl.append([-x[u][i][l], prev[l - 1]])
                else:
                    self.cl.append([-pre[l], x[u][i][l]])
            prev = pre
        self.pairs_done = set()

    def var(self):
        self.nv += 1
        return self.nv

    def pair_clauses(self, u, w):
        """u's label set and w's label set share at most k-2 labels."""
        if (u, w) in self.pairs_done:
            return []
        self.pairs_done.add((u, w)); self.pairs_done.add((w, u))
        k, N, x, z = self.k, self.N, self.x, self.z
        out = []
        a = [self.var() for _ in range(k)]
        for i in range(k):
            for l in range(N):
                out.append([-x[u][i][l], -z[w][l], a[i]])
        for T in itertools.combinations(range(k), k - 1):
            out.append([-a[t] for t in T])
        return out

    def canonical_labels_of(self, facets):
        lab, nxt = {}, 0
        res = [[None] * self.k for _ in range(self.m)]
        for (u, i) in self.slots:
            v = facets[u][i]
            if v not in lab:
                lab[v] = nxt; nxt += 1
            res[u][i] = lab[v]
        return res



def star_cuts(enc, sets):
    """Lazy cuts: in a manifold competitor every vertex star is connected in
    the dual graph.  For a disconnected star of label l with component C,
    u0 in C, w0 in star(l)-C:  z[u0][l] & z[w0][l] -> OR_{v in dC} z[v][l]."""
    from collections import defaultdict
    z = enc.z
    star = defaultdict(list)
    for u, S in enumerate(sets):
        for l in S:
            star[l].append(u)
    cuts = []
    for l, St in star.items():
        Sset = set(St)
        seen = set()
        comps = []
        for s0 in St:
            if s0 in seen:
                continue
            comp = []; stack = [s0]; seen.add(s0)
            while stack:
                a = stack.pop(); comp.append(a)
                for b in enc.adj[a]:
                    if b in Sset and b not in seen:
                        seen.add(b); stack.append(b)
            comps.append(comp)
        if len(comps) > 1:
            for C in comps:
                Cs = set(C)
                bd = {b for a in C for b in enc.adj[a] if b not in Cs}
                w0 = next(x for x in St if x not in Cs)
                cuts.append([-z[C[0]][l], -z[w0][l]] + [z[b][l] for b in bd])
    return cuts

def run(facets, N=None, maxsol=200, verbose=False, conf_budget=None, manifold_only=False):
    facets, nvS = relabel(facets)
    m, k = len(facets), len(facets[0])
    if N is None:
        d = k - 1
        lbt = (m + (d + 2) * (d - 1)) // d if d >= 2 else nvS
        N = max(nvS + 2, lbt)
    t0 = time.time()
    enc = Enc(facets, N)
    S_lab = enc.canonical_labels_of(facets)
    assert max(max(r) for r in S_lab) < N
    solver = Cadical153(bootstrap_with=enc.cl)
    x = enc.x
    solver.add_clause([-x[u][i][S_lab[u][i]] for u in range(m) for i in range(k)])
    canonS = None
    sols = []
    rounds = 0
    while len(sols) < maxsol:
        ok = solver.solve()
        if not ok:
            break
        model = set(l for l in solver.get_model() if l > 0)
        lab = [[next(l for l in range(N) if x[u][i][l] in model) for i in range(k)] for u in range(m)]
        sets = [frozenset(r) for r in lab]
        # lazy non-adjacency check
        viol = []
        idx = {}
        for u in range(m):
            for w in range(u + 1, m):
                if w in enc.adj[u]:
                    continue
                if len(sets[u] & sets[w]) >= k - 1:
                    viol.append((u, w))
        if viol:
            rounds += 1
            for (u, w) in viol:
                for c in enc.pair_clauses(u, w):
                    solver.add_clause(c)
            continue
        if manifold_only:
            cuts = star_cuts(enc, sets)
            if cuts:
                rounds += 1
                for c in cuts:
                    solver.add_clause(c)
                continue
        K = [tuple(sorted(r)) for r in lab]
        KK, nvK = relabel(K)
        if canonS is None:
            canonS = dreadnaut_canon(facets, nvS)
        iso = dreadnaut_canon(KK, nvK) == canonS
        info = dict(nv=nvK, fvec=fvec(KK), iso=iso, links_ok=links_ok(KK), facets=KK)
        sols.append(info)
        if verbose:
            print(f"  sol {len(sols)}: f={info['fvec']} iso={iso} links_ok={info['links_ok']}", flush=True)
        solver.add_clause([-x[u][i][lab[u][i]] for u in range(m) for i in range(k)])
    solver.delete()
    if verbose:
        print(f"  done: m={m} k={k} nv={nvS} N={N} vars={enc.nv} base_clauses={len(enc.cl)} lazy_rounds={rounds} pairs={len(enc.pairs_done)//2} extra_sols={len(sols)} time={time.time()-t0:.1f}s", flush=True)
    return sols
