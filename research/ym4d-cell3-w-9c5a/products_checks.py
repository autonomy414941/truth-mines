"""Short frame circulation, lattice inverse and product-trace checks."""
from collections import defaultdict
from itertools import product
from math import log2
import numpy as np

from stencil import D, ONE, E, adj, check, expq, qmul, unit


def vertices(x, d):
    # The successive rounding marginals are exactly the tent law,
    # including where a coordinate happens to be on a grid hyperplane.
    lst = []
    for v in x:
        k = (v//d)*d
        r = (v-k)/d
        lst.append([(k, 1.-r)]+([(k+d, r)] if r else []))
    for terms in product(*lst):
        yield tuple(a for a, p in terms), np.prod([p for a, p in terms])


def row(x, mu, n):
    y = tuple(x+E[mu])
    parts = [defaultdict(float, {(tuple(x), mu): 1.})]
    def line(w, coef, a, b):
        point = list(a)
        for i in D:
            while point[i] != b[i]:
                sign = 1 if point[i] < b[i] else -1
                if sign < 0:
                    point[i] -= 1
                w[tuple(point), i] += sign*coef
                if sign > 0:
                    point[i] += 1
    d = 1
    while d < n:
        w = defaultdict(float)
        tab = defaultdict(float)
        for X, sign in [(x, 1), (y, -1)]:
            for v, t in vertices(X, d):
                for a, p in vertices(v, 2*d):
                    tab[sign, a] += t*p
                    line(w, sign*t*p, a, v)
            check(all(abs(tab[sign, a]-t) < 1.e-15 for a, t in vertices(X, 2*d)),
                  'dyadic marginal')
        parts.append(w)
        d *= 2
    c = (x[mu]//n)*n
    z = list(x)
    z[mu] = c
    w = defaultdict(float)
    for v, t in vertices(z, n):
        line(w, -t/n, v, v+n*E[mu])
    parts.append(w)
    W = defaultdict(float)
    for term in parts:
        check(sum(map(abs, term.values())) < 10., 'bounded mass per spacing')
        for k, a in term.items():
            W[k] += a
    b = defaultdict(float)
    m, total = 0., np.zeros(4)
    for (z, i), a in W.items():
        b[z] -= a
        b[tuple(z+E[i])] += a
        m += abs(a)*np.max(abs(np.asarray(z)-x))
        total[i] += a
    check(not max(map(abs, b.values())) and not max(abs(total)), 'closed short circulation')
    check(m <= 24*n, 'first absolute moment')
    return W, m, max(abs(a) for a in parts[-1].values())


def inverses():
    rng = np.random.default_rng(35279)
    for n in [2, 4, 8, 16, 32, 64]:
        m = []
        for _ in range(5):
            x = rng.integers(-n, n, 4)
            W, a, c = row(x, rng.integers(4), n)
            m.append((sum(map(abs, W.values())), a/n))
            # If the closing coarse path is omitted, this foil survives:
            # some endpoint has uncancelled divergence of size c.
            check(c >= 1/(8*n), 'open endpoint foil')
        print('spacing, max row mass and normalized first moment', n,
              [round(float(t), 4) for t in np.max(m, axis=0)])
    # Periodic Fourier version of d*d G ell = ell. The identity requires
    # both vanishing divergence and the missing constant mode.
    n, l = 4, 12
    W, _, _ = row(np.array([3, 1, 1, 2]), 0, n)
    w = np.zeros((l,)*4+(4,))
    for (x, i), a in W.items():
        w[tuple(np.asarray(x) % l)+(i,)] += a
    hat = np.fft.fftn(w, axes=tuple(D))
    h = np.expm1(2j*np.pi*np.indices((l,)*4).transpose(1, 2, 3, 4, 0)/l)
    s = (abs(h)**2).sum(axis=-1, keepdims=True)
    v = hat/np.where(s > 0, s, 1.)
    err = s*v-h*(h.conj()*v).sum(axis=-1, keepdims=True)-hat
    check(np.max(abs(err)) < 2.e-14, 'inverse for transverse row')
    print('transverse inverse error', float(np.max(abs(err))))


def products():
    # The first derivative of the score test on the matching factor
    # contracts against a traceless matrix. A double bracket is different.
    u = np.array([.3, -.6, .9])
    T = np.cross(np.eye(3), u)
    check(abs(np.trace(T)) < 1.e-14 and abs(np.trace(T@T)+2*u@u) < 1.e-13,
          'outer vs inner color derivative')
    # Local quaternion second order term in dA. The triple and higher
    # terms must be estimated, rather than claimed identically zero.
    rng = np.random.default_rng(83645)
    x = rng.normal(size=(4, 3))*np.array([1., 1., -1., -1.])[:, None]
    errs = []
    for a in [.05, .025, .0125, .00625]:
        U = expq(a*x)
        p = ONE
        for v in U:
            p = qmul(p, v)
        linear = U[:, 1:].sum(axis=0)
        cross = sum(np.cross(U[i, 1:], U[j, 1:]) for i in range(4) for j in range(i+1, 4))
        errs.append((np.linalg.norm(p[1:]-linear), np.linalg.norm(p[1:]-linear-cross)))
    ratios = np.array(errs)[:-1]/np.array(errs)[1:]
    check(np.max(abs(ratios[-1]-[4., 8.])) < .35, 'color cross expansion')
    print('quadratic and cubic chord halving ratios', ratios.tolist())
    # For an averaged path frame the normalized old vertex factors need
    # length weights. Dropping them as an exact identity is wrong.
    q = expq(np.array([[.4, .15, .33], [.3, -.2, .1]]))
    old = np.array([.93, .8])
    Y = unit(old@q)
    z = qmul(q, adj(Y))[:, 1:]
    check(np.linalg.norm(old@z) < 1.e-12 and np.linalg.norm(z.mean(axis=0)) > .01,
          'length weights foil')


def grids():
    for i in [3, 8, 16, 48]:
        s = 2.**i
        # For the column sum, d-grid lines and one order-two inverse kernel.
        c = sum(2.**(3*d)*sum(2.**(-r)*(1+2.**(3*(r-d))) for r in range(i+1))
                for d in range(i+1))
        check(c < 7*s**3, 'column majorant')
        # At R=s^(3/2), T=s^2, B=s^5 the normalized moment recursion is
        # X^2 <= c s^(-1/2) X + c (s/R)^3.
        R, T, B = s**1.5, s**2, s**5
        err = (s**(-.5)+s*s/B**.5+T*s**.5/B
               +s*log2(2*s)/B**.5+(T/B)**.5*log2(T)**2
               +(T**.5/B)*s**2*log2(T)+(s/R)**1.5)
        check(err <= 10*s**(-.5), 'product error balance')
        check(s**4*T/R**4 > (s/R)**3, 'coarse incidence overcount')
    print('column, product and overcount exponents passed')


if __name__ == '__main__':
    inverses()
    products()
    grids()
