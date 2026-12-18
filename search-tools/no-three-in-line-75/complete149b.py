#!/usr/bin/env python3
"""Generalized micro-completion: delete hitting set H, add |H| points ANYWHERE
(row/col counts <=2) keeping the set clean.
Usage: complete149b.py pointsfile maxH outfile"""
import sys
from itertools import combinations
from math import gcd
from collections import Counter

def load(path):
    toks = open(path).read().split()
    assert toks[0] == 'points'
    k, n = int(toks[1]), int(toks[2]); vals = list(map(int, toks[3:]))
    return n, [(vals[2*i], vals[2*i+1]) for i in range(k)]

def bad_triples(pts):
    out = []
    for trip in combinations(pts, 3):
        (x1,y1),(x2,y2),(x3,y3) = trip
        if (x2-x1)*(y3-y1) == (y2-y1)*(x3-x1): out.append(trip)
    return out

def triples_through(z, others):
    groups = Counter(); zx, zy = z
    for (x, y) in others:
        dx, dy = x-zx, y-zy
        if dx == 0 and dy == 0: continue
        g = gcd(abs(dx), abs(dy)); ux, uy = dx//g, dy//g
        if ux < 0 or (ux == 0 and uy < 0): ux, uy = -ux, -uy
        groups[(ux, uy)] += 1
    return sum(m*(m-1)//2 for m in groups.values())

def hitting_sets(trips, maxsize):
    res = []
    def rec(chosen):
        rem = [t for t in trips if not any(p in chosen for p in t)]
        if not rem:
            res.append(tuple(chosen)); return
        if len(chosen) == maxsize: return
        for p in rem[0]:
            chosen.append(p); rec(chosen); chosen.pop()
    rec([])
    seen = set(); out = []
    for h in sorted(res, key=len):
        s = frozenset(h)
        if s not in seen:
            seen.add(s); out.append(tuple(h))
    return out

def main():
    path, maxH, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    n, pts = load(path)
    trips = bad_triples(pts)
    print(f"triples={len(trips)}", file=sys.stderr)
    if not trips:
        print("already clean", file=sys.stderr); return 0
    hsets = hitting_sets(trips, maxH)
    print(f"hitting sets <={maxH}: {len(hsets)}", file=sys.stderr)
    for hi, H in enumerate(hsets):
        base = [p for p in pts if p not in set(H)]
        occ = set(base)
        colcount = Counter(y for _, y in base)
        rowcount = Counter(x for x, _ in base)
        pool = []
        for r in range(n):
            if rowcount[r] >= 2: continue
            for c in range(n):
                if colcount[c] >= 2 or (r, c) in occ: continue
                if triples_through((r, c), base) == 0:
                    pool.append((r, c))
        print(f"H#{hi} size={len(H)} pool={len(pool)}", file=sys.stderr)
        need = len(H)
        if len(pool) < need: continue
        chosen = []
        rc = Counter(); cc = Counter()
        # order pool arbitrarily; backtrack with index to avoid permutations
        def bt(start):
            if len(chosen) == need: return True
            for si in range(start, len(pool)):
                z = pool[si]
                if rowcount[z[0]] + rc[z[0]] >= 2: continue
                if colcount[z[1]] + cc[z[1]] >= 2: continue
                if triples_through(z, base + chosen) != 0: continue
                chosen.append(z); rc[z[0]] += 1; cc[z[1]] += 1
                if bt(si+1): return True
                chosen.pop(); rc[z[0]] -= 1; cc[z[1]] -= 1
            return False
        if bt(0):
            final = sorted(base + chosen)
            print(f"SOLVED H={H} chosen={chosen}", file=sys.stderr)
            with open(out, 'w') as f:
                f.write(f"points {len(final)} {n}\n")
                for x, y in final: f.write(f"{x} {y}\n")
            return 0
    print("no completion", file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main())
