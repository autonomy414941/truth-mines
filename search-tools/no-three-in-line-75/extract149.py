#!/usr/bin/env python3
"""Extract a 149-point clean subset from an anneal149 checkpoint state:
delete the point lying on the most collinear triples; report remaining triples.
Usage: extract149.py statefile out_points"""
import sys
from itertools import combinations
from collections import Counter

def main():
    toks = open(sys.argv[1]).read().split()
    n = int(toks[0]); vals = list(map(int, toks[1:]))
    p, q = vals[:n], vals[n:2*n]
    pts = [(i, p[i]) for i in range(n)] + [(i, q[i]) for i in range(n)]
    trips = []
    for trip in combinations(pts, 3):
        (x1,y1),(x2,y2),(x3,y3) = trip
        if (x2-x1)*(y3-y1) == (y2-y1)*(x3-x1): trips.append(trip)
    cnt = Counter()
    for t in trips:
        for pt in t: cnt[pt] += 1
    if trips:
        worst, c = cnt.most_common(1)[0]
        print(f"triples={len(trips)} worst={worst} through={c} ecost={len(trips)-c}", file=sys.stderr)
        rest = [pt for pt in pts if pt != worst]
    else:
        worst = pts[0]; rest = pts[1:]
        print("already clean at 150", file=sys.stderr)
    rest.sort()
    # verify
    bad = 0
    for trip in combinations(rest, 3):
        (x1,y1),(x2,y2),(x3,y3) = trip
        if (x2-x1)*(y3-y1) == (y2-y1)*(x3-x1): bad += 1
    print(f"remaining points={len(rest)} triples={bad}", file=sys.stderr)
    with open(sys.argv[2], 'w') as f:
        f.write(f"points {len(rest)} {n}\n")
        for x, y in rest: f.write(f"{x} {y}\n")
    return 0 if bad == 0 and len(rest) == 149 else 2

if __name__ == '__main__':
    sys.exit(main())
