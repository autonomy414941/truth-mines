import sys, random, time, pickle
from collections import defaultdict
import sympy
from partial import *

q = sympy.symbols('q')
def qint(m): return sum(q**i for i in range(m))
def describe(char):
    """Try to write char = q^d * product of q-integers / cyclotomic factorization."""
    d = 0
    while char[d] == 0: d += 1
    poly = sum(c * q**(i - d) for i, c in enumerate(char) if i >= d)
    fac = sympy.factor_list(poly)
    # express each factor: cyclotomic index if cyclotomic
    parts = []
    for f, e in fac[1]:
        deg = sympy.degree(f, q)
        name = None
        for m in range(1, 40):
            if sympy.expand(sympy.cyclotomic_poly(m, q) - f) == 0:
                name = "Phi%d" % m; break
        parts.append((name or str(f)) + ("^%d" % e if e > 1 else ""))
    return d, (str(fac[0]) + "*" if fac[0] != 1 else "") + " ".join(parts)

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    n = int(sys.argv[2])
    which = sys.argv[3] if len(sys.argv) > 3 else 'diag'
    a, b, c = dims
    random.seed(5)
    pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
    if which == 'diag': omega0 = lambda i, j: i * j + pert[(i, j)]
    elif which == 'anti': omega0 = lambda i, j: -i * j + pert[(i, j)]
    res = {}
    for lam in partitions(n):
        if len(lam) > a: continue
        for mu in partitions(n):
            if len(mu) > b: continue
            if mu > lam: continue   # symmetry: only lam >= mu lexicographically
            L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
            out = A0_dims(dims, L, Mu, omega0)
            if not out: continue
            print("lam=%s mu=%s" % (lam, mu))
            for M in sorted(out, reverse=True):
                d, desc = describe(out[M])
                print("    M=%s  q^%d * [%s]   (dim %d)" % (M, d, desc, sum(out[M])), flush=True)
                res[(lam, mu, M)] = out[M]
    pickle.dump(res, open('partial_%dx%dx%d_%d_%s.pkl' % (a, b, c, n, which), 'wb'))
