#!/usr/bin/env python3
"""Check of the structure lemma for connected graphs with no induced tree on 5 vertices (input: graph6).
For every maximum independent set I with |I| >= 4 and every r outside I with exactly 3 neighbours in I:
  (a) every w in I - N_I(r) has a neighbour r_w adjacent to r with N_I(r_w) = {w} + two elements of N_I(r);
  (b) if |I| >= 5 there are i,j in I such that every vertex outside I has trace on I equal to
      {i,j,w}, {i,j}, {i}, {j} or {w} (w in I-{i,j}), and every w in I-{i,j} has a vertex of trace {i,j,w}.
Also reports how many graphs have alpha>=4 and how many of those have a vertex with 3 neighbours in some
maximum independent set."""
import sys
from itertools import combinations
def dec(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        x = ord(ch) - 63; bits += [(x >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    adj = [0] * n; p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]: adj[i] |= 1 << j; adj[j] |= 1 << i
            p += 1
    return n, adj
tot = a4 = withthree = checked = 0
for line in sys.stdin:
    s = line.strip()
    if not s: continue
    n, adj = dec(s); tot += 1
    indep = [m for m in range(1, 1 << n) if all(not (adj[v] & m) for v in range(n) if m >> v & 1)]
    alpha = max(bin(m).count("1") for m in indep)
    if alpha < 4: continue
    a4 += 1; any3 = False
    for I in indep:
        if bin(I).count("1") != alpha: continue
        R = [v for v in range(n) if not I >> v & 1]
        tr = {v: adj[v] & I for v in R}
        for r in R:
            if bin(tr[r]).count("1") != 3: continue
            any3 = True; checked += 1
            for w in range(n):
                if not (I >> w & 1) or (tr[r] >> w & 1): continue
                ok = any((adj[r] >> q & 1) and (tr[q] >> w & 1) and bin(tr[q]).count("1") == 3
                         and bin(tr[q] & tr[r]).count("1") == 2 for q in R)
                assert ok, ("(a) fails", s, I, r, w)
            if alpha >= 5:
                Iv = [v for v in range(n) if I >> v & 1]; good = False
                for i, j in combinations(Iv, 2):
                    pij = (1 << i) | (1 << j); rest = I & ~pij
                    allowed = lambda t: (t == pij or t == 1 << i or t == 1 << j or
                                         (t & pij == pij and bin(t & rest).count("1") == 1) or
                                         (t & pij == 0 and bin(t).count("1") == 1))
                    if all(allowed(tr[v]) for v in R) and all(any(tr[v] == pij | (1 << w) for v in R) for w in Iv if w not in (i, j)):
                        # vertices of traces {i,j,w} and {i,j,w'} with w != w' must be adjacent
                        big = [v for v in R if tr[v] & pij == pij and tr[v] != pij]
                        assert all((adj[x] >> y & 1) for x in big for y in big if tr[x] != tr[y]), ("(b) adjacency fails", s, I)
                        good = True; break
                assert good, ("(b) fails", s, I, r)
    withthree += any3
print("graphs", tot, "alpha>=4:", a4, "with a 3-vertex:", withthree, "(I,r) pairs checked:", checked)
