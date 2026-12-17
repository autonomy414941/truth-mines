#!/usr/bin/env python3
"""Check the hole-trajectory reduction for automata whose letters are permutations
plus one letter c of rank n-1 (c(x)=c(y)=z, m missing from the image of c).

Claims tested against brute-force BFS of the avoiding threshold thr(q):
  D: arcs h->h.g (g permutation letter), h->c(h) for h not in {x,y}.
  R: D-closure of m.
  T_pair: least length of a word whose hole set contains {x,y}.
  (i)  T_pair = 2 + min over (h, v', v2) with m.v' = h (h not in {x,y}) and the
       ordered/unordered pair {c(h), m} routed by v2 onto {x,y} (pair moves need
       both points outside {x,y} when c is applied) of |v'| + |v2|.
  (ii) thr(q) = min(1 + dist_D(m,q), T_pair + 1 + dist_D(z,q)) when z not in R;
       thr(q) = 1 + dist_D(m,q) when z in R (and q unavoidable if q unreachable).
"""
import random
from collections import deque

def bfs_thr(letters, q):
    n = len(letters[0]); Q = frozenset(range(n))
    seen = {Q: 0}; dq = deque([Q])
    while dq:
        S = dq.popleft()
        if q not in S:
            return seen[S]
        for f in letters:
            T = frozenset(f[x] for x in S)
            if T not in seen:
                seen[T] = seen[S] + 1; dq.append(T)
    return None

def bfs_holes_pair(letters, x, y):
    # least |w| with x,y not in Q.w
    n = len(letters[0]); Q = frozenset(range(n))
    seen = {Q: 0}; dq = deque([Q])
    while dq:
        S = dq.popleft()
        if x not in S and y not in S:
            return seen[S]
        for f in letters:
            T = frozenset(f[v] for v in S)
            if T not in seen:
                seen[T] = seen[S] + 1; dq.append(T)
    return None

def single_moves(h, perms, c, x, y):
    out = [g[h] for g in perms]
    if h not in (x, y):
        out.append(c[h])
    return out

def dist_D(src, perms, c, x, y, n):
    d = {src: 0}; dq = deque([src])
    while dq:
        h = dq.popleft()
        for t in single_moves(h, perms, c, x, y):
            if t not in d:
                d[t] = d[h] + 1; dq.append(t)
    return d

def pair_dist(start, perms, c, x, y):
    # unordered pairs of distinct points; c allowed only if both outside {x,y}
    target = frozenset((x, y))
    s0 = frozenset(start)
    d = {s0: 0}; dq = deque([s0])
    while dq:
        P = dq.popleft()
        if P == target:
            return d[P]
        a, b = tuple(P)
        nxt = [frozenset((g[a], g[b])) for g in perms]
        if a not in (x, y) and b not in (x, y):
            nxt.append(frozenset((c[a], c[b])))
        for T in nxt:
            if T not in d:
                d[T] = d[P] + 1; dq.append(T)
    return None

def random_instance(n, nperm, rng):
    perms = []
    for _ in range(nperm):
        p = list(range(n)); rng.shuffle(p); perms.append(p)
    p = list(range(n)); rng.shuffle(p)
    c = p[:]
    x, y = rng.sample(range(n), 2)
    c[y] = c[x]                       # merge x,y
    z = c[x]
    m = p[y]                          # the value no longer hit
    assert m not in c
    return perms, c, x, y, z, m

def main():
    rng = random.Random(2026)
    checked = hard = 0
    for trial in range(4000):
        n = rng.randint(3, 7); nperm = rng.randint(1, 2)
        perms, c, x, y, z, m = random_instance(n, nperm, rng)
        letters = perms + [c]
        dm = dist_D(m, perms, c, x, y, n)
        R = set(dm)
        for q in range(n):
            thr = bfs_thr(letters, q)
            cand = [1 + dm[q]] if q in dm else []
            Tp = bfs_holes_pair(letters, x, y)
            dz = dist_D(z, perms, c, x, y, n)
            if Tp is not None and q in dz:
                cand.append(Tp + 1 + dz[q])
            pred = min(cand) if cand else None
            if q in dm:
                assert thr is not None and thr <= 1 + dm[q] <= n
            if Tp is not None:
                hard += 1
                best = None
                for h, dv in dm.items():
                    if h in (x, y):
                        continue
                    p2 = c[h]
                    if p2 == m:
                        continue
                    pdv = pair_dist((p2, m), perms, c, x, y)
                    if pdv is not None:
                        val = 2 + dv + pdv
                        best = val if best is None else min(best, val)
                assert best == Tp, (perms, c, x, y, q, best, Tp)
            assert pred == thr, (perms, c, x, y, z, m, q, pred, thr)
            checked += 1
    print("checked (automaton,q) pairs:", checked, " pairs with T_pair formula (i) verified:", hard)

if __name__ == "__main__":
    main()
