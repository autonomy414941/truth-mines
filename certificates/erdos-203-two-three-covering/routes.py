"""Rigorous route checks for periods N (arguments: N ...).

For each N prints:
  * S(N) = sum of 1/n_p over primes with n_p | N, after checking that these
    primes exhaust gcd(2^N - 1, 3^N - 1) (cofactor 1), so the list is complete;
  * the Hunter-Worsley upper bound on the covered fraction: S(N) minus a maximum
    spanning tree of forced overlaps 1/(n_p n_q) over pairs with L_p + L_q = Z^2
    (target independent);
  * the exact maximum density of a direction-compatible family (maximum-weight
    clique; pairs compatible iff the common quotient has order gcd(n_p, n_q)),
    which bounds every covering that factors through one linear form.
"""
import sys
from math import gcd

import gmpy2
import networkx as nx

from common import events, joint_index, load_table, primes_for_period


def complete(table, n):
    m = gmpy2.mpz(2) ** n - 1
    g = gmpy2.gcd(m, gmpy2.powmod(3, n, m) - 1)
    for p, *_ in primes_for_period(table, n):
        assert g % p == 0
        while g % p == 0:
            g //= p
    return g == 1


def hunter_bound(ev):
    m = len(ev)
    s = sum(1 / e[1] for e in ev)
    w = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if joint_index(ev[i], ev[j]) == 1:
                w[i][j] = w[j][i] = 1.0 / (ev[i][1] * ev[j][1])
    in_tree, best, total = [False] * m, [-1.0] * m, 0.0
    best[0] = 0.0
    for _ in range(m):
        i = max((k for k in range(m) if not in_tree[k]), key=lambda k: best[k])
        in_tree[i] = True
        total += max(best[i], 0.0)
        for k in range(m):
            if not in_tree[k] and w[i][k] > best[k]:
                best[k] = w[i][k]
    return s, s - total


def max_direction_density(ev):
    graph = nx.Graph()
    for i, e in enumerate(ev):
        graph.add_node(i, weight=int(round(1e9 / e[1])))
    for i in range(len(ev)):
        for j in range(i + 1, len(ev)):
            if joint_index(ev[i], ev[j]) == gcd(ev[i][1], ev[j][1]):
                graph.add_edge(i, j)
    clique, weight = nx.max_weight_clique(graph, weight="weight")
    return weight / 1e9, [ev[i][0] for i in clique]


if __name__ == "__main__":
    table = load_table()
    for n in map(int, sys.argv[1:]):
        ev = events(table, n)
        s, ub = hunter_bound(ev)
        dens, fam = max_direction_density(ev)
        print(n, "complete=%s" % complete(table, n), "events=%d" % len(ev),
              "S=%.4f" % s, "hunter_ub=%.4f" % ub,
              "max_direction_density=%.4f" % dens, fam)
