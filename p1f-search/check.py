#!/usr/bin/env python3
"""Independent checker for perfect 1-factorizations from starters in Z_n.

Input file format (text):
  n u
  x1 y1
  x2 y2
  ...
where the pairs are U-orbit representatives {x,y} if u != 1 (the starter is
the union of the <u>-orbits of the listed pairs), or the full starter pairs
if u == 1. Vertices of K_{n+1} are Z_n plus INF = n.

Checks, with no shared code with the search solver:
  1. expanded pairs are disjoint and cover Z_n \\ {0};
  2. differences +-(x-y) cover Z_n \\ {0} exactly once;
  3. for every pair of distinct factors F_i, F_j (all C(n,2) pairs, not just
     orbit representatives), F_i union F_j is a single cycle.
Exits 0 and prints OK on success; exits 1 with a reason otherwise.
"""
import sys
from itertools import combinations


def load(path):
    with open(path) as f:
        toks = [int(t) for t in f.read().split()]
    n, u = toks[0], toks[1]
    reps = list(zip(toks[2::2], toks[3::2]))
    return n, u, reps


def expand(n, u, reps):
    if u == 1:
        return [tuple(sorted(p)) for p in reps]
    # powers of u
    U = []
    x = 1
    while True:
        U.append(x)
        x = x * u % n
        if x == 1:
            break
    pairs = []
    for (a, b) in reps:
        for t in U:
            pairs.append(tuple(sorted((t * a % n, t * b % n))))
    return pairs


def main():
    path = sys.argv[1]
    n, u, reps = load(path)
    pairs = expand(n, u, reps)
    INF = n
    # 1. partition of Z_n \ {0}
    flat = [v for p in pairs for v in p]
    if sorted(flat) != list(range(1, n)):
        print(f"FAIL: pairs do not partition Z_{n}\\{{0}} (got {len(pairs)} pairs)")
        return 1
    # 2. differences
    diffs = []
    for (a, b) in pairs:
        diffs.append((a - b) % n)
        diffs.append((b - a) % n)
    if sorted(diffs) != list(range(1, n)):
        print("FAIL: differences do not cover nonzero residues exactly once")
        return 1
    # factors: partner arrays
    def factor_partner(i):
        partner = [-1] * (n + 1)
        partner[i] = INF
        partner[INF] = i
        for (a, b) in pairs:
            x, y = (a + i) % n, (b + i) % n
            partner[x] = y
            partner[y] = x
        return partner

    factors = [factor_partner(i) for i in range(n)]
    # sanity: each factor is a perfect matching (involution, no fixed point)
    for i, p in enumerate(factors):
        for v in range(n + 1):
            if p[v] == v or p[v] < 0 or p[p[v]] != v:
                print(f"FAIL: factor {i} is not a perfect matching at vertex {v}")
                return 1
    # 3. all unions Hamiltonian: walk from 0 alternating factors
    checked = 0
    for i, j in combinations(range(n), 2):
        pi, pj = factors[i], factors[j]
        v = 0
        seen = 0
        while True:
            v = pi[v]
            seen += 1
            if v == 0:
                break
            v = pj[v]
            seen += 1
            if v == 0:
                break
            if seen > 2 * (n + 1):
                print(f"FAIL: walk for factors {i},{j} did not close")
                return 1
        if seen != n + 1:
            print(f"FAIL: F_{i} union F_{j} cycle through 0 has length {seen}, not {n+1}")
            return 1
        checked += 1
    print(f"OK: n={n} u={u} reps={len(reps)} pairs={len(pairs)} "
          f"factor-pairs checked={checked}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
