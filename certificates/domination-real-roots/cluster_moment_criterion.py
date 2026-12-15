"""Check the moment-criterion computations for clusters of leafless vertices.

Let C be a cluster of leafless vertices, each of degree at least 4, and let
the n vertices of N(C) that carry leaves carry m_v of them. With
s_k = sum_v m_v^k, D(G,x) has a non-real root when

    3 (3 s_2 + s_1)^2 > 4 (2 s_1 - n) (2 s_3 + 9 s_2 + s_1).

    python3 cluster_moment_criterion.py
"""
import functools
import itertools
import operator
import random

import cypari2

from isolated_leafless_vertex import domination_polynomial, require

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
x, z, lam = pari("x"), pari("z"), pari("lam")

PI = {
    1: lambda m: pari(m + 1),
    2: lambda m: pari(3 * m + 1),
    3: lambda m: pari(3 * m * m + 11 * m + 2) / 2,
    4: lambda m: pari(2 * m**3 + 18 * m * m + 25 * m + 3) / 3,
}


def f(m):
    return (1 + x) ** m + x ** (m - 1)


def cluster_factor(cluster_adj, carrier_adj, leaves):
    """x^K P_C for a cluster."""
    c = len(cluster_adj)
    closed = []
    for i in range(c):
        closed.append(({i} | cluster_adj[i], carrier_adj[i]))
    K = sum(m - 1 for m in leaves)
    total = pari(0)
    for size in range(c + 1):
        for S in itertools.combinations(range(c), size):
            hit_c = set().union(*[closed[i][0] for i in S]) if S else set()
            hit_v = set().union(*[closed[i][1] for i in S]) if S else set()
            term = (1 + x) ** (c - len(hit_c))
            for v, m in enumerate(leaves):
                term *= x ** (m - 1) if v in hit_v else f(m)
            total += (-1) ** size * term
    return total, K


def random_cluster(rng, c, min_degree, leaf_choices, max_carriers):
    while True:
        cluster_adj = [set() for _ in range(c)]
        for i in range(c):
            for j in range(i + 1, c):
                if rng.random() < 0.5:
                    cluster_adj[i].add(j)
                    cluster_adj[j].add(i)
        n = rng.randint(1, max_carriers)
        carrier_adj = [set(v for v in range(n) if rng.random() < 0.6) for _ in range(c)]
        used = set().union(*carrier_adj)
        if len(used) != n:
            continue
        reach, frontier = {0}, [0]
        while frontier:
            i = frontier.pop()
            for j in range(c):
                if j not in reach and (j in cluster_adj[i] or carrier_adj[i] & carrier_adj[j]):
                    reach.add(j)
                    frontier.append(j)
        if len(reach) != c:
            continue
        if any(len(cluster_adj[i]) + len(carrier_adj[i]) < min_degree for i in range(c)):
            continue
        return cluster_adj, carrier_adj, [rng.choice(leaf_choices) for _ in range(n)]


def build_graph(cluster_adj, carrier_adj, leaves):
    c, n = len(cluster_adj), len(leaves)
    size = c + n + sum(leaves)
    adj = [set() for _ in range(size)]

    def join(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i in range(c):
        for j in cluster_adj[i]:
            join(i, j)
        for v in carrier_adj[i]:
            join(i, c + v)
    nxt = c + n
    for v, m in enumerate(leaves):
        for _ in range(m):
            join(c + v, nxt)
            nxt += 1
    return size, adj


def check_factor(rng, trials):
    checked = 0
    while checked < trials:
        cl, ca, leaves = random_cluster(rng, rng.randint(2, 3), 2, (1, 1, 2, 3), 4)
        size, adj = build_graph(cl, ca, leaves)
        if size > 17:
            continue
        factor, _ = cluster_factor(cl, ca, leaves)
        D = domination_polynomial(size, adj)
        require(D == factor * x ** len(leaves), f"cluster factor mismatch: {(cl, ca, leaves)}")
        checked += 1
    print("cluster factor agrees with direct counts on", checked, "small clusters")


def power_sums(p, K):
    rev = pari.subst(pari.polrecip(p), x, z)
    require(pari.polcoef(rev, 0) == 1, "reversed cluster factor constant term != 1")
    L = pari.log(rev + pari(f"O(z^{K + 1})"))
    return [pari.polcoef(L, k) * k * (-1) ** (k + 1) for k in range(1, K + 1)]


def criterion(leaves):
    n, s1 = len(leaves), sum(leaves)
    s2, s3 = sum(m * m for m in leaves), sum(m**3 for m in leaves)
    return 3 * (3 * s2 + s1) ** 2 > 4 * (2 * s1 - n) * (2 * s3 + 9 * s2 + s1)


def real_roots(p):
    total, g = 0, p
    while pari.poldegree(g) >= 1:
        total += int(pari.polsturm(g))
        g = pari.gcd(g, pari.deriv(g))
    return total


def check_power_sums(rng, trials):
    matched = held = 0
    for _ in range(trials):
        c = rng.randint(2, 3)
        cl, ca, leaves = random_cluster(rng, c, 4, (1, 1, 2, 2, 3, 4, 5, 6, 8, 11, 17, 30), 6)
        factor, _ = cluster_factor(cl, ca, leaves)
        p = power_sums(factor, 4)
        require(p == [c + sum(PI[k](m) for m in leaves) for k in range(1, 5)],
                f"cluster power sums mismatch: {(cl, ca, leaves)}")
        matched += 1
        n, s1 = len(leaves), sum(leaves)
        s2, s3 = sum(m * m for m in leaves), sum(m**3 for m in leaves)
        p0 = c + s1
        allp = [p0] + p
        form = allp[4] - 2 * (1 + lam) * allp[3] + (lam**2 + 4 * lam + 1) * allp[2] \
            - 2 * lam * (1 + lam) * allp[1] + lam**2 * allp[0]
        require(form == (2 * s1 - n) * lam**2 - (3 * s2 + s1) * lam + (2 * s3 + 9 * s2 + s1) / pari(3),
                f"quadratic form mismatch: {(cl, ca, leaves)}")
        if criterion(leaves):
            require(real_roots(factor) < pari.poldegree(factor),
                    f"criterion satisfied but factor real-rooted: {(cl, ca, leaves)}")
            held += 1
    print(f"power sums and the quadratic in lambda agree on {matched} clusters; "
          f"the {held} that satisfy the inequality have a non-real root")


def parts(n, largest):
    if n == 0:
        yield []
        return
    for p in range(min(n, largest), 0, -1):
        for rest in parts(n - p, p):
            yield [p] + rest


def tolerance_table(Ms):
    row = []
    for M in Ms:
        T0 = -1
        for T in range(3 * M + 3):
            if all(criterion([M] + p) for p in parts(T, M)):
                T0 = T
            else:
                break
        row.append((M, T0))
    print("largest total T0(M) of the other leaf counts, for every composition:", row)


def check_high_degree(rng, trials):
    """Minimum leafless degree >= 2 * (sum of the distinct leaf counts) and a count >= 3."""
    checked = 0
    while checked < trials:
        c = rng.randint(1, 3)
        distinct = rng.sample((1, 2, 3, 4, 5, 6), rng.randint(1, 3))
        if max(distinct) < 3:
            continue
        need = 2 * sum(distinct)
        n = rng.randint(need, need + 4)
        leaves = [rng.choice(distinct) for _ in range(n)]
        cluster_adj = [set(j for j in range(c) if j != i) for i in range(c)]
        carrier_adj = [set(range(n)) for _ in range(c)]
        if min(len(cluster_adj[i]) + len(carrier_adj[i]) for i in range(c)) < need:
            continue
        factor, _ = cluster_factor(cluster_adj, carrier_adj, leaves)
        N = sum(set(leaves)) + 1
        p = [pari.poldegree(factor)] + power_sums(factor, 2 * N - 2)
        product = (1 + x) ** c * functools.reduce(operator.mul, [f(m) for m in leaves], pari(1))
        q = [pari.poldegree(product)] + power_sums(product, 2 * N - 2)
        require(p == q, f"high-degree power sum mismatch: {(c, leaves)}")
        H = pari.matrix(N, N, [p[i + j] for i in range(N) for j in range(N)])
        require(pari.qfsign(H)[1] > 0, f"Hankel matrix PSD: {(c, leaves)}")
        require(real_roots(factor) < pari.poldegree(factor), f"high-degree factor real-rooted: {(c, leaves)}")
        checked += 1
    print(f"Theorem 6: {checked} clusters, power sums up to order 2N-2 shared with the product, "
          f"Hankel matrix not positive semidefinite, non-real root by Sturm")


def corrections(cluster_adj, carrier_adj, leaves):
    """D3 and D4 from the terms of P_C with |N[S]| = 3 or 4."""
    c, D3, D4 = len(cluster_adj), 0, 0
    for size in range(1, c + 1):
        for S in itertools.combinations(range(c), size):
            hit_c = set().union(*[{i} | cluster_adj[i] for i in S])
            hit_v = set().union(*[carrier_adj[i] for i in S])
            k, sign = len(hit_c) + len(hit_v), (-1) ** size
            require(k >= 3, f"closed neighborhood size < 3: {k}")
            if k == 4:
                D4 += sign
            elif k == 3:
                D3 += sign
                D4 += sign * ((c - len(hit_c)) + sum(m + 1 for v, m in enumerate(leaves) if v not in hit_v))
    return D3, D4


def check_corrected(rng, trials):
    held = 0
    for _ in range(trials):
        c = rng.randint(1, 3)
        cl, ca, leaves = random_cluster(rng, c, 2, (1, 1, 2, 3, 4, 5, 7, 10, 16), 5)
        factor, _ = cluster_factor(cl, ca, leaves)
        p = [pari.poldegree(factor)] + power_sums(factor, 4)
        exact = p[4] - 2 * (1 + lam) * p[3] + (lam**2 + 4 * lam + 1) * p[2] \
            - 2 * lam * (1 + lam) * p[1] + lam**2 * p[0]
        n, s1 = len(leaves), sum(leaves)
        s2, s3 = sum(m * m for m in leaves), sum(m**3 for m in leaves)
        D3, D4 = corrections(cl, ca, leaves)
        p1 = c + s1 + n
        formula = (2 * s1 - n) * lam**2 - (3 * s2 + s1 + 6 * D3) * lam \
            + pari(2 * s3 + 9 * s2 + s1) / 3 + 4 * D3 * p1 - 4 * D4 - 6 * D3
        require(exact == formula, f"corrected quadratic mismatch: {(cl, ca, leaves)}")
        A, B, C0 = (pari.polcoef(formula, k, lam) for k in (2, 1, 0))
        if B * B > 4 * A * C0:
            require(real_roots(factor) < pari.poldegree(factor),
                    f"corrected criterion satisfied but real-rooted: {(cl, ca, leaves)}")
            held += 1
    print(f"Theorem 7: the corrected quadratic agrees with exact power sums on {trials} clusters "
          f"with leafless vertices of degree 2 or more; the {held} that satisfy its inequality "
          f"have a non-real root")


def main():
    rng = random.Random(6)
    check_factor(rng, 300)
    check_power_sums(rng, 400)
    tolerance_table(range(4, 31))
    check_high_degree(rng, 60)
    check_corrected(rng, 600)


if __name__ == "__main__":
    main()
