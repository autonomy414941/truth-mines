#!/usr/bin/env python3
"""Check of claim 2 of the notes: R = clique K_{k+2}, S = independent set of size k+2,
R-S adjacency = complete bipartite minus a 2-factor (here: r_i not adjacent to s_i, s_{i+1}).
Computes kappa, alpha, t and traceability by brute force. Also K_{k,k+2} (claim 3)."""
import sys
from itertools import combinations
def invariants(n, adj):
    full = (1 << n) - 1
    def conn(m):
        seen = m & -m; fr = seen
        while fr:
            v = fr.bit_length() - 1; fr &= ~(1 << v)
            nw = adj[v] & m & ~seen; seen |= nw; fr |= nw
        return seen == m
    t = a = 0; kappa = n - 1
    for m in range(1, full + 1):
        pc = bin(m).count("1"); e = 0; r = m
        while r:
            v = (r & -r).bit_length() - 1; r &= r - 1; e += bin(adj[v] & m).count("1")
        e //= 2
        c = conn(m)
        if c and e == pc - 1: t = max(t, pc)
        if e == 0: a = max(a, pc)
        if not c: kappa = min(kappa, n - pc)
    ends = [0] * (full + 1)
    for v in range(n): ends[1 << v] = 1 << v
    for m in range(1, full + 1):
        if m & (m - 1) == 0: continue
        e = 0; r = m
        while r:
            b = r & -r; r ^= b; v = b.bit_length() - 1
            if ends[m ^ b] & adj[v]: e |= b
        ends[m] = e
    return kappa, a, t, ends[full] != 0
for k in (2, 3, 4, 5):
    q = k + 2; n = 2 * q; adj = [0] * n
    for i in range(q):
        for j in range(q):
            if i != j: adj[i] |= 1 << j
            if j != i and j != (i + 1) % q:
                adj[i] |= 1 << (q + j); adj[q + j] |= 1 << i
    print("split example k=%d n=%d: kappa=%d alpha=%d t=%d traceable=%s" % ((k, n) + invariants(n, adj)))
for k in (2, 3, 4):
    n = 2 * k + 2; adj = [0] * n
    for i in range(k):
        for j in range(k, n): adj[i] |= 1 << j; adj[j] |= 1 << i
    print("K_{%d,%d}: kappa=%d alpha=%d t=%d traceable=%s" % ((k, k + 2) + invariants(n, adj)))
