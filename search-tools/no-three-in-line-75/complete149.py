#!/usr/bin/env python3
"""Exact micro-completion around a 149-point near-miss:
delete a small hitting set H of the bad triples' points, then exhaustively search
for |H| replacement points (one per affected row) making the set clean.
Usage: complete149.py pointsfile maxH outfile"""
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
    cand = list({p for t in trips for p in t})
    res = []
    def rec(chosen, idx):
        rem = [t for t in trips if not any(p in chosen for p in t)]
        if not rem:
            res.append(tuple(chosen)); return
        if len(chosen) == maxsize: return
        # branch on points of first remaining triple
        for p in rem[0]:
            chosen.append(p); rec(chosen, idx+1); chosen.pop()
    rec([], 0)
    # dedupe, keep minimal first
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
    print(f"hitting sets up to {maxH}: {len(hsets)} sizes {Counter(len(h) for h in hsets)}", file=sys.stderr)
    for hi, H in enumerate(hsets):
        base = [p for p in pts if p not in set(H)]
        occ = set(base)
        colcount = Counter(y for _, y in base)
        rowcount = Counter(x for x, _ in base)
        # rows needing a point: rows of H (a row may need 1; if H has 2 pts in same row, need 2 -> handle generally by slots)
        need_rows = []
        for (rx, _) in H: need_rows.append(rx)
        # candidate cells per slot (row)
        slot_cands = []
        feasible = True
        for r in need_rows:
            cands = []
            for c in range(n):
                if (r, c) in occ or colcount[c] >= 2: continue
                if triples_through((r, c), base) == 0:
                    cands.append((r, c))
            slot_cands.append(cands)
            if not cands: feasible = False
        print(f"H#{hi} size={len(H)} cands={[len(c) for c in slot_cands]}", file=sys.stderr)
        if not feasible: continue
        # backtrack slots, maintain colcount<=2 (cols of chosen also), and no triple among new+base:
        # new point z: triples_through(z, base)==0 ensured; need also no triple (z, w, b) with w new chosen, b in base,
        # and no triple of 3 new. Check incrementally: when adding z after chosen list W:
        # triples through z with pairs from base+W must be 0 -> triples_through(z, base+W)==0 (stronger, sufficient & necessary
        # for triples involving z; triples among W+base already ensured inductively, triples of 2 new + base point b:
        # {z,w,b} is counted in triples_through(z, base+W) as pair (w,b) collinear with z ✓; triple {z,w,w2} as pair (w,w2) ✓.)
        chosen = []
        usedcols = Counter()
        def bt(si):
            if si == len(slot_cands): return True
            for z in slot_cands[si]:
                if colcount[z[1]] + usedcols[z[1]] >= 2: continue
                if z in chosen: continue
                if triples_through(z, base + chosen) != 0: continue
                chosen.append(z); usedcols[z[1]] += 1
                if bt(si+1): return True
                chosen.pop(); usedcols[z[1]] -= 1
            return False
        if bt(0):
            final = sorted(base + chosen)
            print(f"SOLVED with H={H} chosen={chosen}", file=sys.stderr)
            with open(out, 'w') as f:
                f.write(f"points {len(final)} {n}\n")
                for x, y in final: f.write(f"{x} {y}\n")
            return 0
    print("no completion found", file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main())
