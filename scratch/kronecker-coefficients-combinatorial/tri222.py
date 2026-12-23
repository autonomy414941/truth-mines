# Brute force: three matrix-crystal structures on 2x2x2 tables, one per direction, each with an arbitrary
# total order on the 4 "columns" (pairs of the other two indices). Does the number of jointly highest weight
# tables equal the Kronecker coefficient for all two-row triples?
import itertools, sys
from kron import *

cells = [(i, j, k) for i in (1, 2) for j in (1, 2) for k in (1, 2)]
pairs = [(1, 1), (1, 2), (2, 1), (2, 2)]

def tables(n):
    # all 2x2x2 tables with total n
    def rec(idx, rem, acc):
        if idx == 7:
            yield tuple(acc + [rem]); return
        for x in range(rem + 1):
            yield from rec(idx + 1, rem - x, acc + [x])
    yield from rec(0, n, [])

def hw(T, d, order):
    # T dict cell->count; direction d in {0,1,2}; order: list of pairs (the other two coords) from first to last.
    # HW iff for every position t: sum_{c <= c_t} A[2,c] <= sum_{c < c_t} A[1,c]
    s1 = 0; s2 = 0
    for c in order:
        cell1 = list(c); cell1.insert(d, 1); cell2 = list(c); cell2.insert(d, 2)
        s2 += T[tuple(cell2)]
        if s2 > s1: return False
        s1 += T[tuple(cell1)]
    return True

def margins(T):
    m = []
    for d in range(3):
        m2 = sum(v for c, v in T.items() if c[d] == 2)
        m.append(m2)
    return tuple(m)

if __name__ != "__main__": raise SystemExit
N = int(sys.argv[1])
orders = list(itertools.permutations(pairs))
# precompute tables per n with HW masks per (d, order)
good = None
for n in range(1, N + 1):
    tabs = [dict(zip(cells, t)) for t in tables(n)]
    # group by margins (second parts); only dominant weights (second part <= n/2)
    byw = {}
    for T in tabs:
        m = margins(T)
        if all(2 * x <= n for x in m):
            byw.setdefault(m, []).append(T)
    target = {m: kron((n - m[0], m[0]) if m[0] else (n,), (n - m[1], m[1]) if m[1] else (n,), (n - m[2], m[2]) if m[2] else (n,)) for m in byw}
    # HW sets per direction and order
    hwsets = {}
    for d in range(3):
        for oi, o in enumerate(orders):
            hwsets[(d, oi)] = {m: frozenset(idx for idx, T in enumerate(byw[m]) if hw(T, d, o)) for m in byw}
    cand = good if good is not None else list(itertools.product(range(24), repeat=3))
    newgood = []
    for (o1, o2, o3) in cand:
        ok = True
        for m in byw:
            c = len(hwsets[(0, o1)][m] & hwsets[(1, o2)][m] & hwsets[(2, o3)][m])
            if c != target[m]:
                ok = False; break
        if ok: newgood.append((o1, o2, o3))
    good = newgood
    print("n=%d: surviving order triples: %d" % (n, len(good)))
    if not good: break
for g_ in good[:10]:
    print([orders[x] for x in g_])
