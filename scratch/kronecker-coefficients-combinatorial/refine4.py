# N = 4: compare ch G_kappa(lam,mu) (functional model) with the sum of the computed degeneration pieces A_0[M]
# (4x4 format, n <= 6, read from the structure pickle) over the matrices M with shell sums kappa.
import pickle, sys
from collections import defaultdict
from rule33 import qbinom, pmul
import funcN
res = pickle.load(open(sys.argv[1], 'rb'))
N = 4
funcN.setN(N)
def shells(M): return tuple(sum(M[i][j] for i in range(N) for j in range(N) if max(i, j) == k) for k in range(N))
def char(entry, n):
    br, left, blocks, dim, status = entry
    nbr = 0
    for b in br: nbr += b[-1] if isinstance(b[-1], int) else 1
    poly = [1]
    for blk in blocks:
        m = left[blk[0][0]][blk[0][1]]
        assert all(left[c[0]][c[1]] == m for c in blk)
        poly = pmul(poly, qbinom(m + len(blk), len(blk)))
    out = [0] * (n + 1)
    for i, cf in enumerate(poly): out[i + nbr] += cf
    assert sum(out) == dim, (entry, out)
    return out
shown = 0
for M, e in res.items():
    if e[0] and shown < 3: print("sample", M, e); shown += 1
groups = defaultdict(lambda: None)
by = {}
for M, e in res.items():
    n = sum(map(sum, M))
    lam = tuple(sum(r) for r in M); mu = tuple(sum(M[i][j] for i in range(N)) for j in range(N))
    key = (lam, mu, shells(M))
    cur = by.setdefault(key, [0] * (n + 1))
    ch = char(e, n)
    for x in range(n + 1): cur[x] += ch[x]
bad = tot = 0
pairs = sorted({(k[0], k[1]) for k in by})
from kron import partitions
for (lam, mu) in pairs:
    n = sum(lam)
    for kap in partitions(n):
        if len(kap) > N: continue
        K = kap + (0,) * (N - len(kap))
        g = funcN.G_char(lam, mu, K)
        r = by.pop((lam, mu, K), [0] * (n + 1))
        tot += 1
        if list(g) != list(r):
            bad += 1
            if bad <= 6: print("  MISMATCH", lam, mu, K, "G", g, "pieces", r)
print("pairs", len(pairs), "triples (lam,mu,kappa)", tot, "mismatches", bad, "leftover keys (non-partition shells):", len(by))
