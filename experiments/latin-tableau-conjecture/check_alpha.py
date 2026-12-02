"""Check the Chow-Tiefenbruck corner formula against independent computations.
(1) max-flow alpha (degree-<=r subgraph) for every partition in a BxB box;
(2) exhaustive subset enumeration (Koenig: r-edge-colourable <=> max degree <= r)
    for every partition with at most NEX cells;
(3) the six-term closed form for two-part shapes against the corner formula;
(4) delta is weakly decreasing and sums to |lambda|."""
import sys
from common import (alpha_ct, alpha_flow, alpha_two_part, cds, cells, partitions)

B = int(sys.argv[1]) if len(sys.argv) > 1 else 7
NEX = int(sys.argv[2]) if len(sys.argv) > 2 else 10


def box_partitions(B):
    for n in range(1, B * B + 1):
        for lam in partitions(n, B):
            if len(lam) <= B:
                yield lam


def alpha_exhaustive_all(lam):
    """For every r: the largest set of boxes with at most r boxes in each row and
    column, by enumerating all subsets of boxes.  Returns dict r -> value."""
    cs = cells(lam)
    best = {}
    for mask in range(1 << len(cs)):
        rows, cols, cnt, md = {}, {}, 0, 0
        for idx, (i, j) in enumerate(cs):
            if mask >> idx & 1:
                rows[i] = rows.get(i, 0) + 1
                cols[j] = cols.get(j, 0) + 1
                cnt += 1
                md = max(md, rows[i], cols[j])
        if cnt > best.get(md, -1):
            best[md] = cnt
    R = max(lam[0], len(lam))
    return {r: max(v for m, v in best.items() if m <= r) for r in range(1, R + 1)}


n1 = 0
for lam in box_partitions(B):
    for r in range(1, max(lam[0], len(lam)) + 1):
        assert alpha_ct(lam, r) == alpha_flow(lam, r), (lam, r)
    d = cds(lam)
    assert all(d[i] >= d[i + 1] for i in range(len(d) - 1)) and sum(d) == sum(lam), lam
    n1 += 1
print("corner formula == max-flow alpha for all %d partitions in a %dx%d box" % (n1, B, B))

n2 = 0
for n in range(1, NEX + 1):
    for lam in partitions(n):
        ex = alpha_exhaustive_all(lam)
        for r, v in ex.items():
            assert alpha_ct(lam, r) == v, (lam, r)
        n2 += 1
print("corner formula == exhaustive alpha for all %d partitions of n <= %d" % (n2, NEX))

n3 = 0
for a in range(2, 13):
    for b in range(1, a):
        for p in range(1, 12):
            for q in range(1, 12):
                lam = [a] * p + [b] * q
                for k in range(0, max(a, p + q) + 3):
                    assert alpha_two_part(a, b, p, q, k) == (alpha_ct(lam, k) if k else 0), (a, b, p, q, k)
                n3 += 1
print("six-term closed form == corner formula on %d two-part shapes (a<=12, p,q<=11)" % n3)
