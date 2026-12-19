#!/usr/bin/env python3
"""Signed 1-factorization census of regular graphs (Schauz's zero-sum test).

For a d-regular graph G on vertices 0..n-1 (placed on a circle in label order),
the sign of a perfect matching M is (-1)^{number of crossing pairs in M}; the sign
of a 1-factorization is the product of the signs of its factors.  By the
Alon-Tarsi / Combinatorial Nullstellensatz argument (Schauz, arXiv:1705.00484,
Corollary 4), S(G) = sum of signs over all 1-factorizations nonzero implies
ch'(G) = d.  G is a "zero-sum graph" if G is class 1 (a 1-factorization exists)
and S(G) = 0.

Usage: geng -q -dD -DD n | python3 census.py
Output per graph: graph6, n, d, number of 1-factorizations, S(G).
"""
import sys
from functools import lru_cache


def parse_g6(s):
    s = s.strip()
    data = [ord(c) - 63 for c in s]
    n = data[0]
    bits = []
    for x in data[1:]:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    edges = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, edges


def analyse(n, edges):
    m = len(edges)
    inc = [[] for _ in range(n)]
    for k, (a, b) in enumerate(edges):
        inc[a].append(k)
        inc[b].append(k)
    # crossing table: edges (a,b),(c,d) with a<b, c<d cross iff a<c<b<d or c<a<d<b
    cross = [[False] * m for _ in range(m)]
    for i, (a, b) in enumerate(edges):
        for j, (c, d) in enumerate(edges):
            if (a < c < b < d) or (c < a < d < b):
                cross[i][j] = True

    def matchings_through(R, e0):
        """Perfect matchings of the spanning subgraph R (bitmask) containing edge e0."""
        out = []
        a, b = edges[e0]
        covered0 = (1 << a) | (1 << b)

        def rec(covered, chosen):
            if covered == (1 << n) - 1:
                out.append(chosen)
                return
            v = 0
            while covered >> v & 1:
                v += 1
            for k in inc[v]:
                if R >> k & 1:
                    x, y = edges[k]
                    w = y if x == v else x
                    if not covered >> w & 1:
                        rec(covered | (1 << v) | (1 << w), chosen | (1 << k))

        rec(covered0, 1 << e0)
        return out

    def sign(M):
        ks = [k for k in range(m) if M >> k & 1]
        c = 0
        for i in range(len(ks)):
            for j in range(i + 1, len(ks)):
                if cross[ks[i]][ks[j]]:
                    c += 1
        return -1 if c & 1 else 1

    @lru_cache(maxsize=None)
    def f(R):
        if R == 0:
            return (1, 1)
        e0 = (R & -R).bit_length() - 1
        tot_s, tot_c = 0, 0
        for M in matchings_through(R, e0):
            s, c = f(R & ~M)
            if c:
                tot_s += sign(M) * s
                tot_c += c
        return (tot_s, tot_c)

    return f((1 << m) - 1)


def main():
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        n, edges = parse_g6(line)
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        d = max(deg)
        s, c = analyse(n, edges)
        print(line, n, d, c, s, flush=True)


if __name__ == "__main__":
    main()
