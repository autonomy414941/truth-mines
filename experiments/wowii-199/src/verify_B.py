#!/usr/bin/env python3
"""Independent check of Lemma B and Theorem S (pure Python, no shared code with the C scanners).
Reads graph6 lines of connected graphs from stdin. For each graph computes by brute force
  t = largest induced tree order, sc = max_S c(G-S)-|S| over nonempty proper S, kappa.
Asserts: sc>=3 -> t>=5 ; sc>=4 -> t>=6 ; (sc>=2 and kappa in {2,3}) -> t>=kappa+3."""
import sys
from itertools import combinations
def dec(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        x = ord(ch) - 63; bits += [(x >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    adj = [set() for _ in range(n)]; p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]: adj[i].add(j); adj[j].add(i)
            p += 1
    return n, adj
def ncomp(vs, adj):
    vs = set(vs); c = 0
    while vs:
        st = [vs.pop()]; c += 1
        while st:
            x = st.pop()
            for y in adj[x]:
                if y in vs: vs.remove(y); st.append(y)
    return c
tot = 0; worst = {}
for line in sys.stdin:
    s = line.split()[0] if line.strip() else None
    if not s: continue
    n, adj = dec(s); V = list(range(n)); tot += 1
    t = 0; sc = -99; kappa = n - 1
    for r in range(1, n + 1):
        for W in combinations(V, r):
            c = ncomp(W, adj)
            e = sum(1 for a, b in combinations(W, 2) if b in adj[a])
            if c == 1 and e == r - 1: t = max(t, r)
            if r < n:
                sc = max(sc, c - (n - r))
                if c > 1: kappa = min(kappa, n - r)
    assert not (sc >= 3 and t < 5), ("B3 fails", s)
    assert not (sc >= 4 and t < 6), ("B4 fails", s)
    assert not (sc >= 2 and kappa in (2, 3) and t < kappa + 3), ("Theorem S fails", s)
    key = (sc, kappa)
    if sc >= 2: worst[key] = min(worst.get(key, 99), t)
print("graphs checked:", tot, " min t by (sc,kappa) for sc>=2:", dict(sorted(worst.items())))
