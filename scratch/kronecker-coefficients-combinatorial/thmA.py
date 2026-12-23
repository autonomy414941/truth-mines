# Direct check of the product identity behind "S^lam (x) S^lam ->> M^lam for lam with distinct parts".
#
# For lam with distinct parts choose row sets R_1, ..., R_a (|R_i| = lam_i, a set partition of 1..n) with
#     r_{i,j} < r_{i+1,j} < r_{i,j+d_i}      (d_i = lam_i - lam_{i+1} >= 1, r_{i,1} < r_{i,2} < ... the elements of R_i).
# Let s  be the tableau with rows R_i written increasingly (then s is standard) and
#     s' the tableau with rows R_i written decreasingly (then its columns decrease).
# Claim: the polytabloids e_s and e_{s'}, viewed as functions on lam-tabloids, have pointwise product
#     +-(indicator of the tabloid t_0 = {R_1 | ... | R_a}).
# The script builds R by a linear extension of the poset above and verifies the claim exactly.
# Usage: python3 thmA.py nmax
import sys, itertools
from kron import partitions

def rows_for(lam):
    a = len(lam)
    cells = [(i, j) for i in range(a) for j in range(lam[i])]
    # potential: (-(distance from the right end), -row) increases along every relation
    cells.sort(key=lambda c: (-(lam[c[0]] - c[1]), -c[0]))
    lab = {c: k + 1 for k, c in enumerate(cells)}
    R = [[lab[(i, j)] for j in range(lam[i])] for i in range(a)]
    for i in range(a):
        assert R[i] == sorted(R[i])
        if i + 1 < a:
            d = lam[i] - lam[i + 1]
            for j in range(lam[i + 1]):
                assert R[i][j] < R[i + 1][j] < R[i][j + d]
    return R

def polytabloid(t, lam):
    # t: list of rows (lists); returns dict tabloid -> sign, tabloid = tuple of frozensets
    a = len(lam)
    cols = [[t[i][j] for i in range(a) if j < lam[i]] for j in range(lam[0])]
    res = {}
    def sign(p):
        s = 1
        for x in range(len(p)):
            for y in range(x + 1, len(p)):
                if p[x] > p[y]: s = -s
        return s
    for choice in itertools.product(*[list(itertools.permutations(range(len(c)))) for c in cols]):
        sg = 1
        rows = [set() for _ in range(a)]
        for c, p in zip(cols, choice):
            sg *= sign(p)
            for i, pi in enumerate(p):
                rows[i].add(c[pi])
        key = tuple(frozenset(r) for r in rows)
        res[key] = res.get(key, 0) + sg
    return {k: v for k, v in res.items() if v}

nmax = int(sys.argv[1])
for n in range(1, nmax + 1):
    cnt = 0
    for lam in partitions(n):
        if len(set(lam)) != len(lam): continue
        R = rows_for(lam)
        s = [list(r) for r in R]
        sp = [list(reversed(r)) for r in R]
        es = polytabloid(s, lam); esp = polytabloid(sp, lam)
        t0 = tuple(frozenset(r) for r in R)
        prod = {k: es[k] * esp[k] for k in es if k in esp}
        assert set(prod) == {t0} and abs(prod[t0]) == 1, (lam, R, prod)
        cnt += 1
    print("n", n, "distinct-part partitions checked", cnt, flush=True)
