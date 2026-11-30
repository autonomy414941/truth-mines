"""Compare `./search cost` with an independent computation on random 3-dimensional spaces.

Usage: python3 cost_crosscheck.py SEED COUNT (run next to the compiled `search`).
"""
import random, subprocess, sys
from itertools import combinations
masks = sorted((1 << i) | (1 << j) for i, j in combinations(range(6), 2))
pair_of = [(m.bit_length() - 1, (m & -m).bit_length() - 1) for m in masks]
def rank_alt(form):
    rows = [0] * 6
    for k, (j, i) in enumerate(pair_of):
        if form >> k & 1:
            rows[i] |= 1 << j; rows[j] |= 1 << i
    r = 0
    for c in range(6):
        p = next((t for t in range(r, 6) if rows[t] >> c & 1), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for t in range(6):
            if t != r and rows[t] >> c & 1: rows[t] ^= rows[r]
        r += 1
    return r
dec = [f for f in range(1, 1 << 15) if rank_alt(f) == 2]
assert len(dec) == 651
isdec = set(dec)
def span(basis):
    v = {0}
    for b in basis: v |= {x ^ b for x in v}
    return v
def rank(vs):
    piv = []
    for x in vs:
        for p in piv: x = min(x, x ^ p)
        if x: piv.append(x)
    return len(piv)
def cost(H):
    S = span(H); h = len(H)
    if rank([x for x in S if x in isdec]) == h: return "at most h+1"
    for d in dec:
        if d in S: continue
        X = span(H + [d])
        if rank([x for x in X if x in isdec]) == h + 1: return "at most h+1"
    for d1, d2 in combinations(dec, 2):
        X = span(H + [d1, d2])
        if len(X) != 1 << (h + 2): continue
        if rank([x for x in X if x in isdec]) == h + 2: return "h+2"
    return "more than h+2"
random.seed(int(sys.argv[1])); n = int(sys.argv[2]); bad = 0; tally = {}
for _ in range(n):
    while True:
        H = [random.randrange(1, 1 << 15) for _ in range(3)]
        if len(span(H)) == 8: break
    mine = cost(H)
    theirs = subprocess.run(["./search", "cost"] + [f"{x:x}" for x in H], capture_output=True, text=True).stdout.strip()
    tally[mine] = tally.get(mine, 0) + 1
    if mine != theirs: bad += 1; print("MISMATCH", H, mine, theirs)
print("checked", n, "mismatches", bad, tally)
