# For format a x b x 2: list all contributing matrices M up to degree n with factorized characters (compact).
import sys, random, pickle
from partial2 import *
dims = tuple(int(x) for x in sys.argv[1].split('x'))
nmax = int(sys.argv[2]); nmin = int(sys.argv[3]) if len(sys.argv) > 3 else 1
a, b, c = dims
random.seed(5)
pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
omega0 = lambda i, j: i * j + pert[(i, j)]
allres = {}
for n in range(nmin, nmax + 1):
    for lam in partitions(n):
        if len(lam) > a: continue
        for mu in partitions(n):
            if len(mu) > b: continue
            L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
            out = A0_dims(dims, L, Mu, omega0)
            for M in sorted(out, reverse=True):
                allres[M] = out[M]
pickle.dump(allres, open('A0_%dx%dx%d_%d.pkl' % (a, b, c, nmax), 'wb'))
for M in sorted(allres, key=lambda M: (sum(map(sum, M)), M)):
    d, desc = describe(allres[M])
    print("n=%d M=%s  q^%d [%s] dim %d" % (sum(map(sum, M)), M, d, desc, sum(allres[M])))
