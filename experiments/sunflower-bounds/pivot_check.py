#!/usr/bin/env python3
"""Independent checker for the 'pivot' upper bounds on f(3, r), r = D + 1, D in {4, 5, 6}.

Sections
  1. Parameters h, g, B and the case bounds; claimed maxima 132, 232, 417.
  2. Exhaustive small-graph checks of the graph lemmas the proof uses.
  3. Concrete instances: random sunflower-free families with planted big stars,
     checked against every intermediate claim of the proof.
  4. Counterexamples and negative controls: each must FAIL the claim it targets.

Usage: python3 pivot_check.py [--seed S] [--trials T]
Exit code 0 iff every check behaves as expected.
"""
import argparse
import itertools as it
import random
import sys
from collections import Counter

FAIL = []


def expect(ok, what):
    print(("  ok   " if ok else "  FAIL ") + what)
    if not ok:
        FAIL.append(what)


# ---------------------------------------------------------------- 1. arithmetic
def CH(D, q):
    """Chvatal-Hanson: max edges of a graph with max degree <= D, matching number <= q."""
    return D * q + (D // 2) * (q // -(-D // 2))


def params(D):
    h, g = CH(D, D), CH(D, D - 1)
    return h, g, (3 * h + 3 * g - 1) // 2


def nbhd_max(D):
    """max 1+u+s over integers with u <= 3g, u+2s <= 3(h-1), s <= 3(D-1) (pair degrees)."""
    h, g, _ = params(D)
    return max(1 + u + min((3 * (h - 1) - u) // 2, 3 * (D - 1)) for u in range(3 * g + 1))


def case_bounds(D, v):
    h, g, B = params(D)
    out = {"0 big": v * (B + 4 * D) // 2}
    if v >= 1:
        out["1 big"] = min((v * B + (v - 1) * 4 * D + h) // 2, h + (v - 1) * (B + h) // 2)
    if v >= 2:
        out[">=2 big"] = 2 * h + (v - 2) * (B + h) // 2
    return out


def section1():
    print("1. parameters and case bounds")
    claimed = {4: 132, 5: 232, 6: 417}
    paper = {4: 146, 5: 255, 6: 474}
    for D in (4, 5, 6):
        h, g, B = params(D)
        c = max(g, 3 * D)
        thm42 = D * (c + 3 * h - 1) // 2
        per_v = {v: max(case_bounds(D, v).values()) for v in range(1, D + 1)}
        top = max(per_v.values())
        mono = all(per_v[v] <= per_v[v + 1] for v in range(1, D))
        print(f"  D={D} r={D+1}: h={h} g={g} B={B} (LP max of 1+u+s incl. pair cap = {nbhd_max(D)})"
              f"  cases at v=D: {case_bounds(D, D)}")
        expect(thm42 == paper[D], f"D={D}: arXiv Thm 4.2 recomputed = {thm42} (paper {paper[D]})")
        expect(top == claimed[D] and mono, f"D={D}: final max = {top} (claimed {claimed[D]}), monotone in v")
        expect(h >= 4 * D >= 10, f"D={D}: h >= 4D >= 10 so 'intersecting <= h' via tau-split is consistent")
    # Chvatal-Hanson formula against brute force on K_6 (sanity only, small D, q)
    for D, q in [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2)]:
        expect(brute_ch(6, D, q) == CH(D, q), f"CH({D},{q}) = {CH(D, q)} matches brute force on K_6")


# ------------------------------------------------------------- graph helpers
def edges_of(n):
    return [frozenset(e) for e in it.combinations(range(n), 2)]


def maxdeg(E):
    d = {}
    for e in E:
        for x in e:
            d[x] = d.get(x, 0) + 1
    return max(d.values(), default=0)


def intersecting(S):
    S = list(S)
    return all(a & b for a, b in it.combinations(S, 2))


def find_matching(sets, k):
    """Return k pairwise disjoint members of `sets` (frozensets) or None. Vertex branching."""
    if k == 0:
        return []
    if len(sets) < k:
        return None
    deg = {}
    for s in sets:
        for x in s:
            deg[x] = deg.get(x, 0) + 1
    w = max(deg, key=deg.get)
    for s in [s for s in sets if w in s]:
        r = find_matching([t for t in sets if not (t & s)], k - 1)
        if r is not None:
            return [s] + r
    return find_matching([s for s in sets if w not in s], k)


def nu(sets):
    k = 0
    while find_matching(list(sets), k + 1) is not None:
        k += 1
    return k


def brute_ch(n, D, q):
    E, best = edges_of(n), 0
    for m in range(1 << len(E)):
        S = [E[i] for i in range(len(E)) if m >> i & 1]
        if len(S) > best and maxdeg(S) <= D and find_matching(S, q + 1) is None:
            best = len(S)
    return best


# ------------------------------------------------------ 2. small-graph lemmas
def section2():
    print("2. exhaustive graph lemmas")
    # L1: an intersecting graph with max degree <= D has <= max(D, 3) edges (star or triangle).
    E = edges_of(6)
    worst = {}
    for m in range(1, 1 << len(E)):
        S = [E[i] for i in range(len(E)) if m >> i & 1]
        if intersecting(S):
            dd = maxdeg(S)
            worst[dd] = max(worst.get(dd, 0), len(S))
    expect(all(worst[d] <= max(d, 3) for d in worst), f"L1 on K_6: max intersecting size by max degree {worst}")
    # L2: two graphs with max degree <= D and > D edges each have disjoint representatives (D >= 4).
    for D, n in [(4, 8), (5, 8), (6, 7)]:
        E, bad = edges_of(n), 0
        for S1 in it.combinations(E, D + 1):
            if maxdeg(S1) > D:
                continue
            C = [f for f in E if all(f & e for e in S1)]   # edges cross-intersecting all of S1
            if intersecting(S1) or len(C) > D:
                bad += 1
        expect(bad == 0, f"L2 D={D}: every S1 (D+1 edges, max deg <= D, on K_{n}) is non-intersecting, cross-set <= 4")
    # L3: nonempty cross-intersecting graphs A, B with max degree <= D: |A|+|B| <= 3D (tau = 2 residues).
    D, E = 4, edges_of(6)
    cache, best = {}, 0
    for m in range(1, 1 << len(E)):
        A = [E[i] for i in range(len(E)) if m >> i & 1]
        if maxdeg(A) > D:
            continue
        C = tuple(f for f in E if all(f & e for e in A))
        if C not in cache:
            cache[C] = max((len(B) for r in range(len(C), 0, -1) for B in it.combinations(C, r)
                            if maxdeg(B) <= D), default=0)
        if cache[C]:
            best = max(best, len(A) + cache[C])
    expect(best <= 3 * D, f"L3 D=4 on K_6: max |A|+|B| = {best} <= 3D = {3*D} (structure gives <= 2D+4)")


# ------------------------------------------------------ 3. instance checker
def sunflower_free(F, D):
    """Triples: no (D+1)-sunflower <=> pair degrees <= D, every point link nu <= D, nu(F) <= D."""
    pts = set().union(*F)
    for p in it.combinations(sorted(pts), 2):
        if sum(1 for T in F if set(p) <= T) > D:
            return False
    for x in pts:
        if find_matching([T - {x} for T in F if x in T], D + 1) is not None:
            return False
    return find_matching(list(F), D + 1) is None


def can_add(F, X, D):
    X = frozenset(X)
    if X in F:
        return False
    for p in it.combinations(X, 2):
        if sum(1 for T in F if set(p) <= T) >= D:
            return False
    for x in X:
        rest = X - {x}
        if find_matching([T - {x} for T in F if x in T and not (T & rest)], D) is not None:
            return False
    return find_matching([T for T in F if not (T & X)], D) is None


def check_instance(F, M, D, stats=None, thr=None):
    """Return list of violated claims for family F with matching M (list of anchors)."""
    h, g, B = params(D)
    bad, n, v = [], len(F), len(M)
    touch = {T: frozenset(i for i, A in enumerate(M) if T & A) for T in F}
    if any(not touch[T] for T in F):
        bad.append("coverage: an edge misses every anchor")
        return bad
    P = [[T for T in F if touch[T] == {i}] for i in range(v)]
    N = [[T for T in F if i in touch[T]] for i in range(v)]
    deg = lambda x: sum(1 for T in F if x in T)
    if any(deg(x) > h for x in set().union(*F)):
        bad.append("point degree > h")
    if any(len(Ni) > B for Ni in N):
        bad.append("closed neighbourhood > B")
    if sum(map(len, P)) + sum(map(len, N)) < 2 * n:
        bad.append("double count")
    for i in range(v):
        if not intersecting(P[i]):
            bad.append(f"P_{i} not intersecting")
        if len(P[i]) > h:
            bad.append(f"|P_{i}| > h")
    if bad:
        return bad
    big = [i for i in range(v) if len(P[i]) > 4 * D]
    if thr is not None:  # mutation: also delete centres of smaller blocks that happen to be stars
        big = [i for i in range(v) if len(P[i]) > thr and frozenset.intersection(*P[i])]
    centre = {}
    for i in big:
        c = frozenset.intersection(*P[i])
        if not (c & M[i]):
            bad.append(f"big block {i} not a star centred in its anchor")
            continue
        x = min(c & M[i])
        centre[i] = x
        L = [T - {x} for T in P[i]]
        if maxdeg(L) > D or any(e & M[j] for e in L for j in range(v) if j != i):
            bad.append(f"private pairs of block {i} violate degree/locality")
    if bad:
        return bad
    for q in (1, 2):
        for Q in it.combinations(big, q):
            X = {centre[i] for i in Q}
            R = [T for T in F if not (T & X)]
            keep = [j for j in range(v) if j not in Q]
            if any(not (touch[T] - set(Q)) for T in R):
                bad.append(f"Q={Q}: residual edge meets no remaining anchor (claim a)")
                continue
            tot = 0
            for j in keep:
                Pj = [T for T in R if touch[T] - set(Q) == {j}]
                Nj = [T for T in R if j in touch[T]]
                tot += len(Pj) + len(Nj)
                if not intersecting(Pj):
                    bad.append(f"Q={Q}: private family at anchor {j} not intersecting (claim b)")
                if stats is not None:
                    stats["new private edges"] += sum(1 for T in Pj if touch[T] & set(Q))
            if n - len(R) > q * h or 2 * len(R) > tot:
                bad.append(f"Q={Q}: deletion count fails")
            if stats is not None:
                stats[f"q={q} deletions checked"] += 1
    nb = "0 big" if not big else ("1 big" if len(big) == 1 else ">=2 big")
    if v >= 1 and n > case_bounds(D, v)[nb]:
        bad.append("final case bound exceeded")
    if stats is not None:
        stats[f"instances with {nb}"] += 1
    return bad


def random_instance(D, rng):
    """Plant disjoint anchors with large stars, then add random triples greedily (sunflower-free)."""
    v0 = rng.choice((D, D, rng.randint(2, D)))
    pool = list(range(3 * v0, 3 * v0 + 4 * D + rng.randint(0, 6)))
    anchors = [frozenset(range(3 * i, 3 * i + 3)) for i in range(v0)]
    F = list(anchors)
    for i in rng.sample(range(v0), rng.randint(1, min(3, v0))):
        x, rest = 3 * i, [3 * i + 1, 3 * i + 2]
        # near-extremal link: two cliques K_{D+1} (one through the anchor pair), then random fill
        k1 = rest + rng.sample(pool, D - 1)
        k2 = rng.sample([p for p in pool if p not in k1], D + 1)
        cand = list(it.combinations(k1, 2)) + list(it.combinations(k2, 2))
        extra = list(it.combinations(rest + pool, 2))
        rng.shuffle(extra)
        for a, b in cand + extra[:6 * D]:
            if can_add(F, {x, a, b}, D):
                F.append(frozenset({x, a, b}))
    anchor_pts = list(range(3 * v0))
    for _ in range(rng.randint(10, 40)):
        # cross edges: 1-2 anchor points plus pool points (these create residual/private interactions)
        m = rng.choice((1, 2, 2))
        X = rng.sample(anchor_pts, m) + rng.sample(pool, 3 - m)
        if can_add(F, X, D):
            F.append(frozenset(X))
    return F, anchors


def max_matching(F, rng):
    G = list(F)
    rng.shuffle(G)
    k = nu(G)
    return find_matching(G, k)


def section3(seed, trials):
    print(f"3. random sunflower-free instances (seed={seed}, trials={trials} per D)")
    rng = random.Random(seed)
    for D in (4, 5):
        stats, viol, seen = Counter(), 0, []
        for _ in range(trials):
            F, anchors = random_instance(D, rng)
            assert sunflower_free(F, D)
            Ms = [max_matching(F, rng)]
            if len(anchors) == len(Ms[0]):  # planted anchors are then a maximum matching too
                Ms.append(anchors)
            for M in Ms:
                seen.append((F, M))
                bad = check_instance(F, M, D, stats)
                viol += bool(bad)
                if bad:
                    print("   ", D, bad)
        expect(viol == 0, f"D={D}: 0 violations of any claim; coverage {dict(stats)}")
        # mutation: drop the size threshold; the deletion claims should now fail somewhere
        mut = sum(any("claim" in b for b in check_instance(F, M, D, thr=0))
                  for F, M in seen)
        expect(mut > 0, f"D={D}: mutation (delete centres of any star block) gives {mut} claim (a)/(b) failures (tests have teeth)")


# ------------------------------------------- 4. counterexamples and controls
def threshold_example(D, extra=False):
    """Star of size exactly 4D at x in anchor A1; deleting x breaks claim (b) at T = A2.
    extra=True adds one more star edge (size 4D+1, 'big') at the cost of a (D+1)-sunflower."""
    x, a, b = "x", "a", "b"
    c, d, e = "c", "d", "e"
    ys = [f"y{j}" for j in range(1, D + 1)]
    link = [(a, b)] + [(a, y) for y in ys[:D - 1]] + [(p, y) for p in "pqs" for y in ys]
    if extra:
        link.append((a, ys[-1]))
    A1, T = frozenset({x, a, b}), frozenset({c, d, e})
    E, Fe = frozenset({a, c, "p"}), frozenset({d, "q", "s"})
    F = [frozenset({x, u, w}) for u, w in link] + [T, E, Fe]
    return F, [A1, T], x, T, E, Fe


def section4():
    print("4. counterexamples and negative controls (each must fail its target claim)")
    for D in (4, 5, 6):
        F, M, x, T, E, Fe = threshold_example(D)
        rng = random.Random(0)
        P1 = [S for S in F if x in S]
        R = [S for S in F if x not in S]
        priv = [S for S in R if S & T]
        expect(sunflower_free(F, D) and nu(F) == 2 and len(P1) == 4 * D,
               f"CX1 D={D}: sunflower-free, nu=2 so {{A1,T}} is maximum, |P_1| = 4D = {4*D} (not big)")
        expect(not intersecting(priv),
               f"CX1 D={D}: deleting the centre of a 4D-star breaks claim (b): E, F disjoint at T")
        expect(check_instance(F, M, D) == [], f"CX1 D={D}: proof's own checks pass (block correctly not big)")
        F2, M2, x2, T2, _, _ = threshold_example(D, extra=True)
        expect(not sunflower_free(F2, D), f"CX2 D={D}: 4D+1 version needs a (D+1)-sunflower (hypothesis used)")
    # Graph lemma needs D >= 3 for 'intersecting => <= D edges': triangle with D = 2.
    tri = [frozenset(p) for p in [(0, 1), (1, 2), (0, 2)]]
    expect(intersecting(tri) and len(tri) > 2 and maxdeg(tri) == 2,
           "CX3 D=2: triangle is intersecting with 3 > D edges, cross-intersecting with itself")
    # Teeth: a maximal but non-maximum matching must be caught.
    F = [frozenset(s) for s in [(1, 2, 3), (1, 4, 5), (2, 6, 7)]]
    expect(check_instance(F, [F[0]], 4) != [], "CX4: non-maximum matching detected (P_1 not intersecting)")
    # Teeth: deleting a non-big centre with t=1 case (b) in a tiny family.
    F = [frozenset(s) for s in [("x", "a", "b"), ("c", "d", "e"), ("a", "c", "p"), ("b", "d", "q")]]
    R = [S for S in F if "x" not in S]
    expect(not intersecting([S for S in R if S & F[1]]), "CX5: 1-edge block, deleting its centre breaks claim (b)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--trials", type=int, default=60)
    a = ap.parse_args()
    section1()
    section2()
    section3(a.seed, a.trials)
    section4()
    print(f"\n{'ALL CHECKS PASSED' if not FAIL else f'{len(FAIL)} FAILED'}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
