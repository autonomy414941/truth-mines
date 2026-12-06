#!/usr/bin/env python3
"""Exact verifier: biclique hom profiles of loopless graphs; incidence right-clone projection."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb


def check(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        check(u != v, "loop in input graph")
        adj[u].add(v); adj[v].add(u)
    return n, adj


def cycle(n, off=0):
    return [(off + i, off + (i + 1) % n) for i in range(n)]


def subsets(n, lo=0):
    return [set(c) for k in range(lo, n + 1) for c in combinations(range(n), k)]


def common(g, A):
    return set(range(g[0])).intersection(*(g[1][a] for a in A))


def hom_brute(g, s, t):  # every map V(K_{s,t}) -> V(G)
    n, adj = g
    return sum(all(f[s + b] in adj[f[a]] for a in range(s) for b in range(t))
               for f in product(range(n), repeat=s + t))


def hom_left(g, s, t):  # left maps; right vertices range over the common neighbourhood
    return sum(len(common(g, set(f))) ** t for f in product(range(g[0]), repeat=s))


@lru_cache(maxsize=None)
def surj(p, amax):  # surjections [p] -> [a] via the Stirling recurrence
    row = (1,) + (0,) * amax
    for _ in range(p):
        row = (0,) + tuple(a * (row[a] + row[a - 1]) for a in range(1, amax + 1))
    return row


def hom_cn(cnt, n, s, t):  # sum over left images A of surj(s,|A|) |CN(A)|^t
    row = surj(s, n)
    return sum(k * row[a] * c ** t for (a, c), k in cnt.items())


def weights(g):  # w_ij with hom(K_{s,t}, G) = sum w_ij i^s j^t for s, t >= 1
    n, adj = g
    nab = Counter()
    for A in subsets(n, 1):
        for B in subsets(n, 1):
            if all(b in adj[a] for a in A for b in B):
                check(not A & B, "complete pair with overlapping supports")
                nab[len(A), len(B)] += 1
    return {(i, j): sum(k * (-1) ** (a + b + i + j) * comb(a, i) * comb(b, j) for (a, b), k in nab.items())
            for i in range(1, n + 1) for j in range(1, n + 1)}


def rep(w, s, t):
    return sum(c * i ** s * j ** t for (i, j), c in w.items() if c)


def profiles(g):
    n = g[0]
    cnt = Counter((len(A), len(common(g, A))) for A in subsets(n, 1))
    grid = tuple(hom_cn(cnt, n, s, t) for s in range(1, n + 1) for t in range(1, n + 1))
    bal = tuple(hom_cn(cnt, n, s, s) for s in range(1, n * n + 1))
    return cnt, grid, bal, hom_cn(cnt, n, 4 * n * n, 8 * n ** 4), hom_cn(cnt, n, 4 * n ** 3, 4 * n ** 3)


def connected(g):
    seen, todo = {0}, [0]
    while todo:
        for u in g[1][todo.pop()] - seen:
            seen.add(u); todo.append(u)
    return len(seen) == g[0]


def biclique_checks():
    n, pairs = 4, list(combinations(range(4), 2))
    maps = [{} for _ in range(4)]  # grid->probe, probe->grid, balanced->probe, probe->balanced
    for mask in range(1 << len(pairs)):
        g = graph(n, [e for k, e in enumerate(pairs) if mask >> k & 1])
        w = weights(g)
        cnt, grid, bal, pg, pb = profiles(g)
        for s, t in product(range(1, n + 1), repeat=2):
            v = hom_left(g, s, t)
            check(v == rep(w, s, t) == hom_cn(cnt, n, s, t), f"profile mismatch mask={mask} s={s} t={t}")
            check(s + t > 4 or v == hom_brute(g, s, t), f"brute mismatch mask={mask} s={s} t={t}")
        check(all(bal[s - 1] == rep(w, s, s) for s in range(1, n * n + 1)), "balanced representation")
        check(pg == rep(w, 4 * n * n, 8 * n ** 4) and pb == rep(w, 4 * n ** 3, 4 * n ** 3), "probe representation")
        for d, key, val in zip(maps, (grid, pg, bal, pb), (pg, grid, pb, bal)):
            d.setdefault(key, set()).add(val)
    check(all(len(v) == 1 for d in maps for v in d.values()), "single probe and finite grid partitions differ")
    check(len(maps[0]) >= len(maps[2]) > 1, "degenerate partitions")
    a, b = graph(5, cycle(4)), graph(5, [(0, k) for k in range(1, 5)])
    pa, pb_ = profiles(a), profiles(b)
    check(pa[2] == pb_[2] and pa[4] == pb_[4], "K22+K1 vs K14 balanced profiles should agree")
    check(pa[1] != pb_[1] and pa[3] != pb_[3], "K22+K1 vs K14 grid profiles should differ")
    check((hom_brute(a, 1, 2), hom_brute(b, 1, 2)) == (16, 20), "star counts K22+K1 vs K14")
    c10, c55 = graph(10, cycle(10)), graph(10, cycle(5) + cycle(5, 5))
    for g in (c10, c55):
        check(all(len(x) == 2 for x in g[1]), "not 2-regular")
        check(all(len(common(g, P)) <= 1 for P in subsets(10, 2) if len(P) == 2), "contains K22")
        check(all(not g[1][u] & g[1][v] for v in range(10) for u in g[1][v]), "contains triangle")
    check(connected(c10) and not connected(c55), "C10 and 2C5 should be nonisomorphic")
    check(profiles(c10)[1:] == profiles(c55)[1:], "C10 vs 2C5 profiles should agree")
    check(hom_left(c10, 2, 3) == hom_left(c55, 2, 3), "C10 vs 2C5 direct K23 count")
    check(profiles(graph(8, cycle(8)))[1] != profiles(graph(8, cycle(4) + cycle(4, 4)))[1], "C8 vs 2C4 should differ")
    return len(maps[0]), len(maps[2])


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))])


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1) if p and q else []
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def pscale(p, c):
    return trim([c * a for a in p])


def zpow(k):  # (1+y)^k as a polynomial in y
    return [comb(k, i) for i in range(k + 1)]


def badd(F, k, p):  # F: x-degree -> polynomial in y
    F[k] = padd(F.get(k, []), p)


def indep_counts(n, edges):  # independent sets S u R of the vertex-edge incidence graph by (|S|, |R|)
    cnt = Counter()
    for mask in range(1 << (n + len(edges))):
        S = {v for v in range(n) if mask >> v & 1}
        R = [e for k, e in enumerate(edges) if mask >> (n + k) & 1]
        if not any(set(e) & S for e in R):
            cnt[len(S), len(R)] += 1
    return cnt


def clone_series(cnt, j):  # right weight w -> (1+y)^j - 1
    wj, F = padd(zpow(j), [-1]), {}
    for (s, r), k in cnt.items():
        p = [1]
        for _ in range(r):
            p = pmul(p, wj)
        badd(F, s, pscale(p, k))
    return {k: p for k, p in F.items() if p}


def clone_brute(n, edges, j):  # independent sets of B with each edge-vertex cloned j times
    clones, F = [e for e in edges for _ in range(j)], {}
    for mask in range(1 << (n + len(clones))):
        S = {v for v in range(n) if mask >> v & 1}
        R = [e for k, e in enumerate(clones) if mask >> (n + k) & 1]
        if not any(set(e) & S for e in R):
            badd(F, len(S), [0] * len(R) + [1])
    return {k: p for k, p in F.items() if p}


@lru_cache(maxsize=None)
def cofactor(j, nodes, mode):
    p = [1]
    for a, b in combinations([h for h in range(nodes + 1) if h != j], 2):
        p = pmul(p, padd(zpow(b), pscale(zpow(a), -1)))
    if mode == "top":
        return tuple(pscale(p, (-1) ** (nodes - j)))
    p = pmul(p, zpow(nodes * (nodes + 1) // 2 - j))
    return tuple(pscale(p, (-1) ** j if mode == "bottom" else 1))


def combine(Fs, mode):
    out = {}
    for j, F in enumerate(Fs):
        for k, p in F.items():
            badd(out, k, pmul(list(cofactor(j, len(Fs) - 1, mode)), p))
    return {k: p for k, p in out.items() if p}


def times_vdm(nodes, coeffs):
    V = [1]
    for a, b in combinations(range(nodes + 1), 2):
        V = pmul(V, padd(zpow(b), pscale(zpow(a), -1)))
    check(bool(V), "zero Vandermonde")
    return {k: pscale(V, c) for k, c in enumerate(coeffs) if c}


def incidence_checks():
    reps = {}
    for mask in range(64):
        es = [e for k, e in enumerate(combinations(range(4), 2)) if mask >> k & 1]
        key = min(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in es)) for p in permutations(range(4)))
        reps.setdefault(key, es)
    check(len(reps) == 11, "order-4 isomorphism classes")
    graphs = [(4, es) for es in reps.values()] + [(5, cycle(5)), (5, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]),
                                                  (5, [(a, b) for a in range(2) for b in range(2, 5)])]
    for n, es in ((3, [(0, 1), (1, 2)]), (3, cycle(3))):
        cnt = indep_counts(n, es)
        check(all(clone_brute(n, es, j) == clone_series(cnt, j) for j in range(3)), "right-clone substitution")
    flips = 0
    for n, es in graphs:
        m, cnt = len(es), indep_counts(n, es)
        VC = [sum(all(set(e) & S for e in es) for S in subsets(n) if len(S) == k) for k in range(n + 1)]
        UNTOUCHED = [sum(not any(set(e) & S for e in es) for S in subsets(n) if len(S) == k) for k in range(n + 1)]
        EC = [sum(set().union(*map(set, c)) == set(range(n)) for c in combinations(es, k)) for k in range(m + 1)]
        Fs = [clone_series(cnt, j) for j in range(m + 1)]
        target = times_vdm(m, VC)
        check(combine(Fs, "bottom") == target, f"Vandermonde x vertex-cover identity fails for {es}")
        check(combine(Fs, "top") == times_vdm(m, UNTOUCHED), f"top-coefficient extraction fails for {es}")
        Ts = [clone_series(Counter({(r, s): k for (s, r), k in cnt.items()}), j) for j in range(n + 1)]
        check(combine(Ts, "bottom") == times_vdm(n, EC), f"transposed projection should give edge covers {es}")
        if m:
            check(combine(Fs, "unsigned") != target, f"sign control not detected for {es}")
            check(combine(Fs, "top") != target, f"wrong-coefficient control not detected for {es}")
            check((combine(Ts, "bottom") == times_vdm(n, VC)) == (trim(EC[:]) == trim(VC[:])),
                  f"orientation control for {es}")
            flips += EC != VC
    check(flips > 0, "orientation control never active")
    return len(graphs)


if __name__ == "__main__":
    grid_classes, bal_classes = biclique_checks()
    count = incidence_checks()
    print(f"OK: order-4 grid classes={grid_classes}, balanced classes={bal_classes}; incidence graphs={count}")
