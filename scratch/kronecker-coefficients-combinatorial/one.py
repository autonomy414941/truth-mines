# structure of all pieces for one (lam, mu) pair
import sys, random, sympy, builtins
import piece_struct as ps
from partial3 import *
dims = tuple(int(x) for x in sys.argv[1].split('x'))
a, b, c = dims
random.seed(5)
pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
omega0 = lambda i, j: i * j + pert[(i, j)]
X = {(i, j): sympy.Symbol('x%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
Y = {(i, j): sympy.Symbol('y%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
gens = [X[k] for k in sorted(X)] + [Y[k] for k in sorted(Y)]
builtins.gens = gens
ps.gens = gens
for arg in sys.argv[2:]:
    lam, mu = eval(arg)
    L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
    print("lam, mu =", L, Mu, flush=True)
    ps.analyse(dims, L, Mu, omega0, X, Y, {})
