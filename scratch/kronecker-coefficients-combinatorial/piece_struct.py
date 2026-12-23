# For each leading matrix M (format a x b x 2): factor the gcd of the initial forms into brackets, and determine
# the symmetry (cell swaps) of the quotient space.  Prints one line per M.
import sys, random, pickle, itertools
from collections import defaultdict
import sympy
from partial3 import *

def analyse(dims, lam, mu, omega0, X, Y, results):
    a, b, c = dims
    out = initial_forms(dims, lam, mu, omega0)
    for M in sorted(out, reverse=True):
        polys = [sympy.Poly(to_sympy(poly, cells, X, Y), *gens) for (k, poly, cells) in out[M]]
        g = polys[0]
        for f in polys[1:]:
            g = sympy.gcd(g, f)
        fl = sympy.factor_list(g.as_expr())
        brackets = []
        ok = True
        for fac, e in fl[1]:
            syms = sorted(fac.free_symbols, key=str)
            cellsin = sorted(set((int(str(s)[1]), int(str(s)[2])) for s in syms))
            if len(cellsin) == 2 and sympy.Poly(fac, *syms).total_degree() == 2 and len(syms) == 4:
                brackets.append((cellsin[0], cellsin[1], e))
            elif len(cellsin) == 1 and len(syms) == 1:
                ok = False
            else:
                ok = False
        quot = [sympy.div(f, g)[0] for f in polys]
        # leftover degrees
        left = [[M[i][j] for j in range(b)] for i in range(a)]
        for (c1, c2, e) in brackets:
            left[c1[0] - 1][c1[1] - 1] -= e; left[c2[0] - 1][c2[1] - 1] -= e
        cellsL = [(i, j) for i in range(a) for j in range(b) if left[i][j] > 0]
        full = 1
        for (i, j) in cellsL: full *= left[i][j] + 1
        # swap tests
        def span_rank(pl):
            monos = sorted(set(m for p in pl for m in p.monoms()))
            idx = {m: t for t, m in enumerate(monos)}
            Mx = sympy.zeros(len(pl), len(monos))
            for r, p in enumerate(pl):
                for m, cf in p.terms(): Mx[r, idx[m]] = cf
            return Mx.rank()
        d = len(quot)
        swaps = []
        for c1, c2 in itertools.combinations(cellsL, 2):
            if left[c1[0]][c1[1]] != left[c2[0]][c2[1]]: continue
            sub = {X[c1]: X[c2], X[c2]: X[c1], Y[c1]: Y[c2], Y[c2]: Y[c1]}
            sw = [sympy.Poly(p.as_expr().xreplace(sub), *gens) for p in quot]
            if all((p - q2).is_zero for p, q2 in zip(quot, sw)):
                swaps.append(((c1[0] + 1, c1[1] + 1), (c2[0] + 1, c2[1] + 1)))
        # blocks under swaps
        parent = {cl: cl for cl in cellsL}
        def find(x):
            while parent[x] != x: x = parent[x]
            return x
        for c1, c2 in swaps:
            parent[find((c1[0] - 1, c1[1] - 1))] = find((c2[0] - 1, c2[1] - 1))
        blocks = defaultdict(list)
        for cl in cellsL: blocks[find(cl)].append(cl)
        exp = 1
        for bl in blocks.values():
            r = len(bl); m = left[bl[0][0]][bl[0][1]]
            exp *= sympy.binomial(m + r, r)
        desc = " ".join("Sym^%d(%s;deg %d)" % (len(bl), ",".join("%d%d" % (i + 1, j + 1) for i, j in bl), left[bl[0][0]][bl[0][1]]) if len(bl) > 1
                        else "%d%d^%d" % (bl[0][0] + 1, bl[0][1] + 1, left[bl[0][0]][bl[0][1]]) for bl in sorted(blocks.values()))
        br = " ".join("[%d%d,%d%d]^%d" % (c1[0], c1[1], c2[0], c2[1], e) for c1, c2, e in brackets)
        status = "OK" if (ok and exp == d) else ("FULL?" if not ok else "dim %d vs sym-inv %d (full %d)" % (d, exp, full))
        print("M=%s | %s | %s | dim %d | %s" % (M, br, desc, d, status), flush=True)
        results[M] = (brackets, left, sorted(blocks.values()), d, status)

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    nmin, nmax = int(sys.argv[2]), int(sys.argv[3])
    a, b, c = dims
    random.seed(5)
    pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
    omega0 = lambda i, j: i * j + pert[(i, j)]
    X = {(i, j): sympy.Symbol('x%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
    Y = {(i, j): sympy.Symbol('y%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
    gens = [X[k] for k in sorted(X)] + [Y[k] for k in sorted(Y)]
    import builtins; builtins.gens = gens
    results = {}
    for n in range(nmin, nmax + 1):
        for lam in partitions(n):
            if len(lam) > a: continue
            for mu in partitions(n):
                if len(mu) > b: continue
                L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
                analyse(dims, L, Mu, omega0, X, Y, results)
    pickle.dump(results, open('struct_%dx%dx%d_%d_%d.pkl' % (a, b, c, nmin, nmax), 'wb'))
