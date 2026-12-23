# Extract actual initial forms of U_a x U_b invariants (c=2) w.r.t. the layer-independent weight omega0, per matrix M,
# and factor out brackets [l_c, l_c'] = x_c y_c' - y_c x_c'.
import sys, random, time, pickle, itertools
from collections import defaultdict
import numpy as np
import sympy
from fractions import Fraction
from partial import *

def rat_reconstruct(a, p=P):
    # rational reconstruction of a mod p
    a %= p
    if a == 0: return Fraction(0)
    r0, r1 = p, a; s0, s1 = 0, 1
    bound = int((p // 2) ** 0.5)
    while r1 > bound:
        qq = r0 // r1
        r0, r1 = r1, r0 - qq * r1
        s0, s1 = s1, s0 - qq * s1
    if s1 == 0 or abs(s1) > bound: raise ValueError("no reconstruction")
    return Fraction(r1, s1)

def initial_forms(dims, lam, mu, omega0, p=P):
    """Returns dict M -> list of (k, poly dict table->Fraction) initial forms (reduced echelon) with leading multidegree M."""
    a, b, c = dims
    n = sum(lam)
    out = defaultdict(list)
    for k in range(n + 1):
        margs = (lam, mu, (n - k, k))
        cells, tabs, basis = hw12_space(dims, margs)
        if basis.shape[0] == 0: continue
        Ms = [matrix_of(t, cells, dims) for t in tabs]
        wt = lambda M: sum(omega0(i + 1, j + 1) * M[i][j] for i in range(a) for j in range(b))
        order = sorted(range(len(tabs)), key=lambda i: (wt(Ms[i]), Ms[i]), reverse=True)
        Mat = basis[:, order].copy() % p
        rows, cols = Mat.shape
        r = 0; piv = []
        for cidx in range(cols):
            if r >= rows: break
            nz = np.nonzero(Mat[r:, cidx])[0]
            if len(nz) == 0: continue
            pr = r + nz[0]
            if pr != r: Mat[[r, pr]] = Mat[[pr, r]]
            inv = pow(int(Mat[r, cidx]), p - 2, p)
            Mat[r] = (Mat[r] * inv) % p
            for o in np.nonzero(Mat[:, cidx])[0]:
                if o != r: Mat[o] = (Mat[o] - Mat[o, cidx] * Mat[r]) % p
            piv.append(cidx); r += 1
        for ri, cidx in enumerate(piv):
            M = Ms[order[cidx]]
            poly = {}
            for cc in np.nonzero(Mat[ri])[0]:
                t = tabs[order[cc]]
                if Ms[order[cc]] == M:
                    poly[t] = rat_reconstruct(int(Mat[ri, cc]))
            out[M].append((k, poly, cells))
    return out

def to_sympy(poly, cells, X, Y):
    expr = 0
    for t, coef in poly.items():
        term = sympy.Rational(coef.numerator, coef.denominator)
        for cl, e in zip(cells, t):
            if e:
                v = X[(cl[0], cl[1])] if cl[2] == 0 else Y[(cl[0], cl[1])]
                term *= v ** e
        expr += term
    return expr

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    lam = eval(sys.argv[2]); mu = eval(sys.argv[3])
    a, b, c = dims
    random.seed(5)
    pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
    omega0 = lambda i, j: i * j + pert[(i, j)]
    L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
    X = {(i, j): sympy.Symbol('x%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
    Y = {(i, j): sympy.Symbol('y%d%d' % (i + 1, j + 1)) for i in range(a) for j in range(b)}
    out = initial_forms(dims, L, Mu, omega0)
    for M in sorted(out, reverse=True):
        print("M =", M, " #forms:", len(out[M]))
        polys = [to_sympy(poly, cells, X, Y) for (k, poly, cells) in out[M]]
        g = polys[0]
        for f in polys[1:]:
            g = sympy.gcd(g, f)
        print("   gcd of all initial forms:", sympy.factor(g))
        for (k, poly, cells), f in list(zip(out[M], polys))[:6]:
            print("   k=%d: %s" % (k, sympy.factor(f)))
