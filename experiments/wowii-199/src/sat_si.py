#!/usr/bin/env python3
"""CEGAR SAT search in the family 'S plus independent set I', |S| = s, |I| = s+2+extra.
Looks for a graph (edges inside S free, S-I edges free, I independent) with
  * no induced tree on k+3 vertices,
  * G - Y connected for every Y subset of S with |Y| < k.
Such a graph has no Hamiltonian path (S is a scattering set); replacing every vertex of I by a clique of
k twins keeps the tree number and gives connectivity >= k, i.e. a counterexample to WOWII 199.
usage: sat_si.py s extra k"""
import sys, itertools, time
from pysat.solvers import Cadical153
def main():
    s, extra, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    m = s + 2 + extra; n = s + m; S = list(range(s)); I = list(range(s, n)); T = k + 3
    var = {}
    for u in range(s):
        for v in range(u + 1, n): var[(u, v)] = len(var) + 1
    e = lambda u, v: var.get((u, v) if u < v else (v, u))
    sol = Cadical153(); nxt = [len(var)]
    for c in I:
        for sub in itertools.combinations(S, s - k + 1): sol.add_clause([e(v, c) for v in sub])
    for a, b in zip(I, I[1:]):          # symmetry: rows of I in non-increasing lexicographic order
        eqp = None
        for v in S:
            x, y = e(v, a), e(v, b); nxt[0] += 1; eq = nxt[0]
            if eqp is None:
                sol.add_clause([x, -y]); sol.add_clause([-eq, x, -y]); sol.add_clause([-eq, -x, y])
                sol.add_clause([eq, x, y]); sol.add_clause([eq, -x, -y])
            else:
                sol.add_clause([-eqp, x, -y]); sol.add_clause([-eq, eqp]); sol.add_clause([-eq, x, -y]); sol.add_clause([-eq, -x, y])
                sol.add_clause([eq, -eqp, x, y]); sol.add_clause([eq, -eqp, -x, -y])
            eqp = eq
    full = (1 << n) - 1; it = ntree = ncut = 0; t0 = time.time()
    while True:
        it += 1
        if not sol.solve():
            print(f"UNSAT s={s} |I|={m} k={k} iterations={it} tree_clauses={ntree} cut_clauses={ncut} time={time.time()-t0:.0f}s"); return
        model = sol.get_model(); adj = [0] * n
        for (u, v), x in var.items():
            if model[x - 1] > 0: adj[u] |= 1 << v; adj[v] |= 1 << u
        added = 0
        for r in range(k):
            for Y in itertools.combinations(S, r):
                rem = full
                for y in Y: rem &= ~(1 << y)
                seen = rem & -rem; fr = seen
                while fr:
                    v = fr.bit_length() - 1; fr &= ~(1 << v); nw = adj[v] & rem & ~seen; seen |= nw; fr |= nw
                if seen != rem:
                    A = [v for v in range(n) if seen >> v & 1]; B = [v for v in range(n) if (rem & ~seen) >> v & 1]
                    sol.add_clause([e(a, b) for a in A for b in B if e(a, b)]); added += 1; ncut += 1
        if not added:
            found = set()
            def ext(mask, forb, size):
                if len(found) >= 400: return
                if size == T: found.add(mask); return
                one = two = 0; mm = mask
                while mm:
                    w = mm & -mm; mm ^= w; a = adj[w.bit_length() - 1]; two |= one & a; one |= a
                cand = one & ~two & ~mask & ~forb
                while cand:
                    v = cand & -cand; cand ^= v; ext(mask | v, forb, size + 1); forb |= v
            for v0 in range(n):
                ext(1 << v0, (1 << v0) - 1, 1)
                if len(found) >= 400: break
            for mask in found:
                W = [v for v in range(n) if mask >> v & 1]; cl = []
                for a, b in itertools.combinations(W, 2):
                    x = e(a, b)
                    if x is not None: cl.append(-x if adj[a] >> b & 1 else x)
                sol.add_clause(cl); added += 1; ntree += 1
        if not added:
            print(f"SAT s={s} |I|={m} k={k}: COUNTEREXAMPLE CANDIDATE edges=", sorted(p for p, x in var.items() if model[x - 1] > 0)); return
main()
