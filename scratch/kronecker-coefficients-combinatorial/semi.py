# Analyse the support semigroup of A0 (set of leading matrices M) from a pickle: indecomposables, linear inequalities.
import sys, pickle, itertools
from partial2 import describe
res = pickle.load(open(sys.argv[1], 'rb'))
Ms = sorted(res, key=lambda M: (sum(map(sum, M)), M))
S = set(Ms)
a, b = len(Ms[0]), len(Ms[0][0])
def sub(M, N):
    D = tuple(tuple(x - y for x, y in zip(r, s)) for r, s in zip(M, N))
    return D if all(x >= 0 for r in D for x in r) else None
ind = []
for M in Ms:
    dec = False
    for N in Ms:
        if N == M: continue
        D = sub(M, N)
        if D is not None and D in S:
            dec = True; break
    if not dec: ind.append(M)
print("number of M:", len(Ms), " indecomposables:", len(ind))
for M in ind:
    d, desc = describe(res[M])
    print("  n=%d M=%s lam=%s mu=%s  q^%d [%s] dim %d" % (sum(map(sum, M)), M, tuple(map(sum, M)), tuple(map(sum, zip(*M))), d, desc, sum(res[M])))
# which cells are ever nonzero
nz = [[max(M[i][j] for M in Ms) for j in range(b)] for i in range(a)]
print("max entries per cell:", nz)
