#!/usr/bin/env python3
"""Alon-Tarsi check that every edge-deleted subgraph G-e is d-edge-choosable.

For H = L(G-e) with graph polynomial prod_{uv in E(H)} (x_u - x_v) we look for a
monomial with all exponents <= d-1 and nonzero coefficient (Combinatorial
Nullstellensatz).  Coefficients are computed exactly by expanding the product
with exponent caps (terms exceeding the cap can never contribute).
"""
import sys
import networkx as nx
from collections import defaultdict


def at_monomial(Hadj_edges, N, cap):
    # dynamic expansion: dict exponent-tuple -> coefficient, prune exponents > cap
    poly = {tuple([0] * N): 1}
    for (u, v) in Hadj_edges:
        new = defaultdict(int)
        for e, c in poly.items():
            if e[u] < cap:
                l = list(e); l[u] += 1
                new[tuple(l)] += c
            if e[v] < cap:
                l = list(e); l[v] += 1
                new[tuple(l)] -= c
        poly = {e: c for e, c in new.items() if c != 0}
    return poly


def main():
    for line in sys.stdin:
        s = line.strip()
        if not s:
            continue
        G = nx.from_graph6_bytes(s.encode())
        d = max(dict(G.degree()).values())
        edges = sorted((min(u, v), max(u, v)) for u, v in G.edges())
        ok_all = True
        for e in edges:
            G2 = G.copy(); G2.remove_edge(*e)
            E2 = sorted((min(u, v), max(u, v)) for u, v in G2.edges())
            idx = {x: i for i, x in enumerate(E2)}
            Hedges = []
            for i in range(len(E2)):
                for j in range(i + 1, len(E2)):
                    if set(E2[i]) & set(E2[j]):
                        Hedges.append((i, j))
            poly = at_monomial(Hedges, len(E2), d - 1)
            nz = len(poly)
            if nz == 0:
                ok_all = False
            print(f'  {s} minus {e}: nonzero capped monomials {nz}', flush=True)
        print(s, 'ALL G-e AT-choosable' if ok_all else 'SOME G-e NOT certified', flush=True)


if __name__ == '__main__':
    main()
