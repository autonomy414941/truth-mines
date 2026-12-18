#!/usr/bin/env python3
"""Independent brute-force checker for no-three-in-line configs.
Input format: line1 n; line2 permutation p; line3 permutation q.
Or a points file: line1 'points k n'; then k lines 'x y'."""
import sys
from itertools import combinations

def load(path):
    toks = open(path).read().split()
    if toks[0] == 'points':
        k, n = int(toks[1]), int(toks[2])
        vals = list(map(int, toks[3:]))
        pts = [(vals[2*i], vals[2*i+1]) for i in range(k)]
        return n, pts
    n = int(toks[0])
    vals = list(map(int, toks[1:]))
    p, q = vals[:n], vals[n:2*n]
    assert sorted(p) == list(range(n)) and sorted(q) == list(range(n)), "not permutations"
    assert all(p[i] != q[i] for i in range(n)), "double point"
    return n, [(i, p[i]) for i in range(n)] + [(i, q[i]) for i in range(n)]

def main():
    n, pts = load(sys.argv[1])
    assert len(set(pts)) == len(pts), "duplicate points"
    assert all(0 <= x < n and 0 <= y < n for x, y in pts), "out of bounds"
    bad = []
    for a, b, c in combinations(pts, 3):
        if (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0]):
            bad.append((a, b, c))
    print(f"n={n} points={len(pts)} collinear_triples={len(bad)}")
    for t in bad[:20]:
        print(" BAD", t)
    print("OK" if not bad else "FAIL")
    return 0 if not bad else 1

if __name__ == '__main__':
    sys.exit(main())
