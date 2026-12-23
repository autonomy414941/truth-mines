# Symmetric Boolean functions h on m variables (0/1 sequences h(0..m)): minimum of deg_2 + deg_3 over non-constant h,
# and the minimum of max(deg_2, deg_3).  deg_p = largest j with (Delta^j h)(0) != 0 mod p.
import sys
from math import comb
def degs_from_seq(seq, p):
    m = len(seq) - 1
    cur = list(seq); deg = 0
    for j in range(m + 1):
        if cur[0] % p: deg = j
        cur = [(cur[i + 1] - cur[i]) for i in range(len(cur) - 1)]
    return deg
def best(m, dmax):
    bs = None; bm = None; exs = None
    seen = set()
    for d in range(0, dmax + 1):
        for cbits in range(1 << (d + 1)):
            if not (cbits >> d) & 1: continue      # exact degree d over F_2
            seq = tuple(sum(((cbits >> j) & 1) * comb(w, j) for j in range(d + 1)) & 1 for w in range(m + 1))
            if len(set(seq)) == 1: continue
            D = degs_from_seq(seq, 3)
            if bs is None or d + D < bs: bs = d + D; exs = (d, D, seq)
            if bm is None or max(d, D) < bm: bm = max(d, D)
    return bs, bm, exs
for m in range(2, int(sys.argv[1]) + 1):
    bs, bm, ex = best(m, min(m, int(sys.argv[2])))
    print(f"m={m}: min(deg2+deg3) = {bs} (m+1 = {m+1}), min max = {bm}; example (d,D) = {ex[0]},{ex[1]} seq {''.join(map(str, ex[2]))}", flush=True)
