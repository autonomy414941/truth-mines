# Compare the M-graded decomposition for different layer-independent "diagonal" (supermodular) weights.
import sys, random, pickle
from partial import *
dims = tuple(int(x) for x in sys.argv[1].split('x'))
nmax = int(sys.argv[2])
a, b, c = dims
random.seed(11)
pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
W = {
 'ij':      lambda i, j: i * j + pert[(i, j)],
 'sumsq':   lambda i, j: (i + j) ** 2 + pert[(i, j)],
 'exp':     lambda i, j: 3.0 ** (i + j) + pert[(i, j)],
 'minij':   lambda i, j: min(i, j) * 10 + 0.01 * i * j + pert[(i, j)],
 'i2j':     lambda i, j: i * i * j + pert[(i, j)],
 'neg':     lambda i, j: -((i - j) ** 2) * 1.0 + 0.001 * i * j + pert[(i, j)],
}
ref = None
for name, om in W.items():
    allres = {}
    for n in range(1, nmax + 1):
        for lam in partitions(n):
            if len(lam) > a: continue
            for mu in partitions(n):
                if len(mu) > b: continue
                L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
                out = A0_dims(dims, L, Mu, om)
                for M in out: allres[M] = tuple(out[M])
    if ref is None: ref = allres; print(name, "pieces:", len(allres))
    else:
        same = (allres == ref)
        diff = [M for M in set(allres) | set(ref) if allres.get(M) != ref.get(M)]
        print(name, "pieces:", len(allres), "identical to 'ij':", same, "differences:", len(diff), sorted(diff)[:4])
