#!/usr/bin/env python3
"""Greedy-deletion exact completion: delete a hitting set plus extra blocking points
(chosen to maximize the candidate pool), then backtrack to add the same number back.
Usage: complete149c.py pointsfile seconds seed outfile"""
import sys, random, time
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

def pool_of(base, n):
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
    return pool

def try_complete(base, need, n, rng):
    pool = pool_of(base, n)
    if len(pool) < need: return None
    colcount = Counter(y for _, y in base)
    rowcount = Counter(x for x, _ in base)
    rng.shuffle(pool)
    chosen = []
    rc = Counter(); cc = Counter()
    nodes = [0]
    def bt(start):
        nodes[0] += 1
        if nodes[0] > 200000: return False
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
    return list(chosen) if bt(0) else None

def main():
    path, seconds, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed)
    n, pts = load(path)
    trips = bad_triples(pts)
    print(f"triples={len(trips)}", file=sys.stderr)
    t0 = time.time()
    attempt = 0
    while time.time()-t0 < seconds:
        attempt += 1
        # randomized greedy hitting set
        rem = list(trips); D = []
        while rem:
            cover = Counter()
            for t in rem:
                for p in t: cover[p] += 1
            best = max(cover, key=lambda p: cover[p]*1024 + rng.random()*768)
            D.append(best)
            rem = [t for t in rem if best not in t]
        # extra deletions: greedily add point maximizing pool growth (sample candidates)
        target_extra = rng.randint(2, 9)
        base = [p for p in pts if p not in set(D)]
        for _ in range(target_extra):
            curpool = len(pool_of(base, n))
            cand = rng.sample(base, min(24, len(base)))
            bestp, bestgain = None, -1
            for p in cand:
                b2 = [q for q in base if q != p]
                gain = len(pool_of(b2, n)) - curpool
                if gain > bestgain: bestgain, bestp = gain, p
            D.append(bestp)
            base = [q for q in base if q != bestp]
        need = len(D)
        pool = pool_of(base, n)
        print(f"attempt {attempt}: |D|={need} pool={len(pool)}", file=sys.stderr)
        chosen = try_complete(base, need, n, rng)
        if chosen is not None:
            final = sorted(base + chosen)
            print(f"SOLVED D={D} chosen={chosen}", file=sys.stderr)
            with open(out, 'w') as f:
                f.write(f"points {len(final)} {n}\n")
                for x, y in final: f.write(f"{x} {y}\n")
            return 0
    print("no completion in time", file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main())
