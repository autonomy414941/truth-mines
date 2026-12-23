# Symmetric XOR decompositions MAJ_n = a (+) b: a symmetric F2-degree <= d, b symmetric Boolean F3-degree <= D.
# For symmetric functions on n bits: deg_p <= j  iff  table on w=0..n lies in span_{F_p}{ C(w,i) mod p : i<=j }.
import itertools, sys
from math import comb
def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % p: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [(v*inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f*b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def sym_deg(table, p):
    n = len(table) - 1
    for j in range(n+1):
        basis = [[comb(w, i) % p for w in range(n+1)] for i in range(j+1)]
        if rank_mod(basis + [list(table)], p) == rank_mod(basis, p): return j
    return n
def run(n):
    h = (n+1)//2
    maj = [1 if w >= h else 0 for w in range(n+1)]
    best = {}
    for d in range(0, n+1):
        basis = [[comb(w, i) % 2 for w in range(n+1)] for i in range(d+1)]
        seen = set(); bestD = None
        for coeffs in itertools.product([0,1], repeat=d+1):
            a = tuple(sum(c*bv[w] for c, bv in zip(coeffs, basis)) % 2 for w in range(n+1))
            if a in seen: continue
            seen.add(a)
            b = [m ^ x for m, x in zip(maj, a)]
            D = sym_deg(b, 3)
            if bestD is None or D < bestD: bestD = D
        best[d] = bestD
    return best
for n in [3,5,7,9,11,13,15,17,19,21]:
    b = run(n)
    # print Pareto front
    front = []; last = None
    for d in sorted(b):
        if last is None or b[d] < last: front.append((d, b[d])); last = b[d]
    print(n, 'symmetric Pareto (d2, D3):', front)
