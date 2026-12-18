#!/usr/bin/env python3
"""Points-space local search for 149-point no-three-in-line near-misses.
Moves: relocate a point within its row; swap columns of two points in different rows.
Usage: refine149.py pointsfile seconds seed outfile"""
import sys, random, time
from math import gcd
from collections import Counter

def load(path):
    toks = open(path).read().split()
    assert toks[0] == 'points'
    k, n = int(toks[1]), int(toks[2]); vals = list(map(int, toks[3:]))
    return n, [(vals[2*i], vals[2*i+1]) for i in range(k)]

def triples_through(z, others):
    groups = Counter()
    zx, zy = z
    for (x, y) in others:
        dx, dy = x-zx, y-zy
        if dx == 0 and dy == 0: continue
        g = gcd(abs(dx), abs(dy)); ux, uy = dx//g, dy//g
        if ux < 0 or (ux == 0 and uy < 0): ux, uy = -ux, -uy
        groups[(ux, uy)] += 1
    return sum(m*(m-1)//2 for m in groups.values())

def total_triples(pts):
    s = 0
    for i, z in enumerate(pts):
        s += triples_through(z, pts[:i]+pts[i+1:])
    return s//3

def main():
    path, seconds, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed)
    n, pts = load(path)
    pts = list(pts)
    occ = set(pts)
    colcount = Counter(y for _, y in pts)
    cur = total_triples(pts)
    best = cur; bestpts = pts[:]
    print(f"start triples={cur}", file=sys.stderr)
    t0 = time.time()
    it = 0
    while time.time()-t0 < seconds:
        it += 1
        # points involved in triples
        badidx = [i for i, z in enumerate(pts) if triples_through(z, pts[:i]+pts[i+1:]) > 0]
        if not badidx:
            best = 0; bestpts = pts[:]; break
        # exhaustive relocation search over bad points
        bestmove = None; bestnew = cur
        for i in badidx:
            (rx, cy) = pts[i]
            others = pts[:i]+pts[i+1:]
            old_through = triples_through((rx, cy), others)
            for c in range(n):
                if c == cy or (rx, c) in occ: continue
                if colcount[c] >= 2: continue
                new_through = triples_through((rx, c), others)
                newtot = cur - old_through + new_through
                if newtot < bestnew or (newtot == bestnew and bestmove is not None and rng.random() < 0.05):
                    if newtot < bestnew or bestmove is not None:
                        bestnew = newtot; bestmove = ('reloc', i, c)
        # exhaustive column-swap search: bad point with any other point
        for i in badidx:
            (rx, cy) = pts[i]
            for j in range(len(pts)):
                if j == i: continue
                (sx, sy) = pts[j]
                if sx == rx or sy == cy: continue
                if (rx, sy) in occ or (sx, cy) in occ: continue
                # delta: remove both, add swapped
                rest = [p for k, p in enumerate(pts) if k != i and k != j]
                old = triples_through((rx, cy), rest) + triples_through((sx, sy), rest + [(rx, cy)])
                new = triples_through((rx, sy), rest) + triples_through((sx, cy), rest + [(rx, sy)])
                newtot = cur - old + new
                if newtot < bestnew:
                    bestnew = newtot; bestmove = ('swap', i, j)
        if bestmove is not None and bestnew < cur:
            if bestmove[0] == 'reloc':
                _, i, c = bestmove
                occ.discard(pts[i]); colcount[pts[i][1]] -= 1
                pts[i] = (pts[i][0], c); occ.add(pts[i]); colcount[c] += 1
            else:
                _, i, j = bestmove
                occ.discard(pts[i]); occ.discard(pts[j])
                pi, pj = pts[i], pts[j]
                pts[i] = (pi[0], pj[1]); pts[j] = (pj[0], pi[1])
                occ.add(pts[i]); occ.add(pts[j])
            cur = bestnew
            if cur < best:
                best = cur; bestpts = pts[:]
                print(f"iter {it} triples={cur}", file=sys.stderr)
                with open(out, 'w') as f:
                    f.write(f"points {len(bestpts)} {n}\n")
                    for x, y in sorted(bestpts): f.write(f"{x} {y}\n")
                if best == 0: break
        else:
            # perturb: random relocations of bad points
            for _ in range(3):
                i = rng.choice(badidx)
                rx, cy = pts[i]
                cands = [c for c in range(n) if c != cy and (rx, c) not in occ and colcount[c] < 2]
                if not cands: continue
                c = rng.choice(cands)
                occ.discard(pts[i]); colcount[cy] -= 1
                pts[i] = (rx, c); occ.add(pts[i]); colcount[c] += 1
            cur = total_triples(pts)
            if cur < best:
                best = cur; bestpts = pts[:]
    print(f"BEST {best} iters {it}", file=sys.stderr)
    with open(out, 'w') as f:
        f.write(f"points {len(bestpts)} {n}\n")
        for x, y in sorted(bestpts): f.write(f"{x} {y}\n")
    return 0 if best == 0 else 2

if __name__ == '__main__':
    sys.exit(main())
