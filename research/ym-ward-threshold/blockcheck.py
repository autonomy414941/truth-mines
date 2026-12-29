#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent finite checks for Boundary influence for Wilson blocks.

Python 3 with NumPy and SciPy. Runs without test data or a network.
Use OPENBLAS_NUM_THREADS=1. Finite checks do not establish uniform limits.
"""
import json
from itertools import combinations, product
from math import cos, exp, pi, sin, sqrt
from collections import Counter

import numpy as np
from scipy import sparse
from scipy.fft import dstn, idstn, dct, idct
from scipy.integrate import quad
from scipy.sparse.linalg import cg


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


rng = np.random.default_rng(473829)
axes = range(4)


def step(x, j, sign=1):
    return tuple(a+sign*(b == j) for b, a in enumerate(x))


def maxabs(x):
    return float(np.max(np.abs(x)))


def cells(n, q):
    for face in combinations(axes, q):
        for x in product(*(range(0, n+1) if i in face else range(1, n+1)
                           for i in axes)):
            yield x, face


def incidence(lo, hi):
    rows, cols, vals = [], [], []
    for (x, dirs), r in hi.items():
        for k, j in enumerate(dirs):
            a = tuple(i for i in dirs if i != j)
            for y, c in ((x, -1), (step(x, j), 1)):
                if (y, a) in lo:
                    cols.append(lo[y, a])
                    rows.append(r)
                    vals.append(c * (-1)**k)
    return sparse.csr_matrix((vals, (rows, cols)), shape=(len(hi), len(lo)))


def direct(n):
    N = n+1
    V, E, P, Q = [{a: k for k, a in enumerate(cells(n, q))} for q in range(4)]
    m = N*n**3
    check(len(E) == 4*m, 'edge count')
    occurrences = Counter()
    for x, (i, j) in P:
        for e in ((x, (i,)), (x, (j,)), (step(x, j), (i,)), (step(x, i), (j,))):
            if e not in E:
                occurrences[e] += 1
    # Even at a column end, each source occurs on just one action face.
    ev = [y for (y, a) in occurrences if a == (0,)]
    check(len(ev) == 6*N*n**2, 'exterior sources')
    check(all(occurrences[y, (0,)] == 1 for y in ev), 'one face')
    g, b, c = incidence(V, E), incidence(E, P), incidence(P, Q)
    check((b@g).nnz == (c@b).nnz == 0, 'relative boundary')
    d = sparse.diags([-np.ones(n), np.ones(n)], [0, -1], shape=(N, n),
                     format='csr', dtype=int)
    L1 = b.T@b + g@g.T
    L2 = c.T@c + b@b.T
    for L, faces in ((L1, E), (L2, P)):
        L = L.tocsr()
        for (x, I), k in faces.items():
            row = {k: 8-sum(x[j] in (0, n) for j in I)}
            for j, sign in product(axes, (-1, 1)):
                key = step(x, j, sign), I
                if key in faces:
                    row[faces[key]] = -1
            sl = slice(L.indptr[k], L.indptr[k+1])
            check(row == dict(zip(L.indices[sl], L.data[sl])),
                  'mixed boundary identity')
    u = max(1, N//3)
    ss = np.zeros(len(P))
    ss[P[(u, 0, u, u), (0, 1)]] = 1
    try:
        a, ret = cg(L1, -b.T@ss, rtol=1.e-13)
    except TypeError:  # SciPy before 1.12.
        a, ret = cg(L1, -b.T@ss, tol=1.e-13)
    check(ret == 0, 'Dirichlet solve')
    f = b@a+ss
    check(maxabs(b.T@f) < 1.e-12 and maxabs(g.T@a) < 1.e-12, 'Maxwell curl')
    # An independent sine-cosine inverse, no plaquette matrix.
    j = np.arange(N)
    lam = 4*np.sin(j*pi/(2*N))**2
    h = np.zeros((N, n, n, n))
    h[u, 0, u-1, u-1] = 1
    tr = dct(dstn(h, axes=(1, 2, 3), type=1), axis=0, type=2, norm='ortho')
    tr /= (lam[:, None, None, None]+lam[None, 1:, None, None]
           +lam[None, None, 1:, None]+lam[None, None, None, 1:])
    k = idstn(idct(tr, axis=0, type=2, norm='ortho'), axes=(1, 2, 3), type=1)
    # D has the negative of the derivative convention in incidence.
    deriv = np.einsum('ki,abij->abkj', -d.toarray(), k)
    target = np.array([f[r] for (x, dirs), r in P.items()
                       if dirs == (0, 2)]).reshape(deriv.shape)
    err = min(maxabs(deriv-target), maxabs(deriv+target))
    check(err < 2.e-12, 'single link transverse response')
    check(np.linalg.norm(deriv) > .01, 'nonzero response')
    # A pure boundary gauge changes links with zero response.
    w = rng.normal(size=(N+1,)*4)
    ext = {(x, i): w[step(x, i)]-w[x] for x, (i,) in occurrences}
    z = np.zeros(len(P))
    for (x, (i, j)), ix in P.items():
        z[ix] = (ext.get((x, i), 0)+ext.get((step(x, i), j), 0)
                 -ext.get((step(x, j), i), 0)-ext.get((x, j), 0))
    A = np.array([w[step(x, i)]-w[x] for x, (i,) in E])
    check(maxabs(z+b@A) < 1.e-13, 'exact gauge foil')
    return {'side': n, 'm': m, 'extDirection': len(ev),
            'normalizationRatio': len(ev)/m, 'responseResidual': err,
            'fixedBound': 6*n*n/N}


def kernel(N):
    # Directly integrate over a unit of macroscopic time. Check the
    # reflection inequality also outside that time window.
    angles = pi*np.arange(1, N)/N
    lam = 4*np.sin(angles/2)**2
    s = lambda x: np.sin(angles*x)
    k, u, x = int(np.ceil(2*N/3)), N//3, N//2
    def factors(t):
        w = 2*np.exp(-t*N*N*lam)/N
        return np.array([1/N + (np.cos(angles*(x+.5))*w)@np.cos(angles*(u+.5)),
                         (s(x)*w)@s(1), ((s(k+1)-s(k))*w)@s(u), (s(x)*w)@s(u)])
    for t in np.geomspace(1/N**2, 10, 100):
        check(factors(t)[2] < 2.e-14, 'tail heat sign')
    low = -N**6*quad(lambda t: np.prod(factors(t)), .1, .6,
                     epsabs=1.e-15/N**6)[0]
    check(low > 1.e-4, 'macroscopic response')
    return float(low)


def patch(n):
    N = n+1
    x = np.arange(1, N)
    w = 4*np.sin(pi*x/(2*N))**2
    den = w[:, None, None]+w[None, :, None]+w[None, None, :]
    h = np.zeros((N+1,)*3)
    masks = np.zeros((n, n), dtype=int)
    frac, errs = [], []
    for k, l in product(range(4), repeat=2):
        a = abs(x[:, None]/N - (2.5+k)/8) < 1/16
        z = abs(x[None, :]/N - (2.5+l)/8) < 1/16
        B = a*z
        masks += B
        M = B.sum()
        check(M > 0, 'nonempty patch')
        h[0, 1:N, 1:N] = B
        src = np.zeros((n, n, n))
        src[0] = B
        v = idstn(dstn(src, type=1)/den, type=1)
        h[1:N, 1:N, 1:N] = v
        err = maxabs(6*v-h[2:, 1:N, 1:N]-h[:-2, 1:N, 1:N]
                     -h[1:N, 2:, 1:N]-h[1:N, :-2, 1:N]
                     -h[1:N, 1:N, 2:]-h[1:N, 1:N, :-2])
        errs.append(err)
        check(err < 1.e-12 and v.min() > 0, 'harmonic extension')
        G = np.diff(h[:, 1:N, 1:N], axis=0)
        frac.append(float(np.mean(abs(G[N//3:2*N//3]) > .01*M/N**3)))
        # Summation by parts in unscaled variables.
        a = h.copy()
        a[1:N, 1:N, 1:N] += rng.normal(size=v.shape)
        bdy = sum((np.diff(a-h, axis=i)*np.diff(h, axis=i)).sum()
                  for i in range(3))
        check(abs(bdy) < 2.e-10, 'calibration')
    check(masks.max() == 1 and min(frac) > .2, 'separated supports')
    return {'n': n, 'maxResidual': max(errs), 'minBulkFraction': min(frac)}


def mult(x, y):
    z = np.empty_like(x)
    z[0] = x[0]*y[0]-x[1:]@y[1:]
    z[1:] = x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:], y[1:])
    return z


def inv(x):
    return x*np.array([1., -1., -1., -1.])


def qe(x):
    r = np.linalg.norm(x)
    return np.r_[cos(r), np.sinc(r/pi)*x]


def paths():
    count = 0
    largest = 0
    for N in (2, 3, 7, 19):
        for _ in range(22):
            one = np.array([1., 0., 0., 0.])
            D = [one]+[qe(x) for x in rng.normal(size=(N-1, 3))]+[one]
            L, R = [[qe(x) for x in rng.normal(size=(N, 3))] for _ in range(2)]
            P, Q, angles = [one], [one], []
            for t, (g, f) in enumerate(zip(L, R)):
                P.append(mult(P[-1], g))
                Q.append(mult(Q[-1], f))
                W = mult(mult(g, D[t+1]), inv(mult(D[t], f)))
                angles.append(W[0])
            V = [mult(mult(p, d), mult(inv(q), Q[-1])) for p, d, q in zip(P, D, Q)]
            check(maxabs(V[-1]-P[-1])+maxabs(V[0]-Q[-1]) < 1.e-13, 'endpoints')
            res = maxabs(np.array(angles)-np.einsum('ij,ij->i', V[1:], V[:-1]))
            largest = max(largest, res)
            check(res < 2.e-13, 'noncommuting plaquette lengths')
            count += N
    return {'noncommutingSteps': count, 'residual': largest}


def losses():
    # Sharp radial expansion. For SU(2), min(1-cos r - wr) occurs
    # at arcsin(w) near zero. A quartic comparison would lose two powers.
    import decimal as de
    de.getcontext().prec = 70
    D = de.Decimal
    def deficit(w):
        y = w
        # arcsin via the absolutely convergent Taylor series.
        val = w
        for k in range(1, 60):
            y *= w*w*D(2*k-1)**2/(2*k*(2*k+1))
            val += y
        cosw = D(1)
        y = D(1)
        for k in range(1, 60):
            y *= -w*w/(2*k*(2*k-1))
            cosw += y
        return ((1-w*w).sqrt()-cosw+w*(val-w))/w**6
    ratios = [float(deficit(D(10)**(-k))) for k in range(1, 8)]
    check(abs(ratios[-1]-1/72) < 1.e-12 and max(ratios) < .02, 'sixth order')
    w, r = np.meshgrid(np.linspace(0, .1, 101), np.linspace(0, pi, 2001))
    slack = (np.cos(w)-np.cos(r)-w*(r-w)-.08*(r-w)**2+.1*w**6)
    check(slack.min() > -1.e-14, 'pointwise radial inequality')
    # Angular term is essential: in R^3 the uncorrected shifted shell
    # integral has ratio 1+2*b*w^2 to the origin after integrating the
    # radial variable over the whole real line. Use its actual half-line.
    data = []
    for b in (100, 10000, 1000000, 100000000):
        v = .05*sqrt(b)
        def integrand(x, angular):
            r = v+x
            t = v*r
            avg = -np.expm1(-t)/t if angular and t > 0 else 1
            return exp(-x*x)*r*r*avg
        pair = [quad(integrand, max(-v, -12), 12, args=(a,),
                     epsabs=1.e-11)[0] for a in (True, False)]
        check(pair[0] < 4, 'angular cap')
        data.append(pair)
    check(data[-1][1] > 100000, 'radial only fails')
    return {'sextic': ratios, 'angularAndRadial': data}


def hessian():
    # Perturb an Abelian face with truly non-Abelian directions. Test
    # projection of the first derivative and the second-order bound.
    signs = np.array([1, 1, -1, -1])
    err, negative = [], 0
    for _ in range(90):
        X = rng.normal(size=3)
        X /= np.linalg.norm(X)
        c = rng.uniform(-.1, .1, size=4)
        q = c[:, None]*X
        delta = rng.normal(size=q.shape)
        def action(t):
            z = np.array([1., 0., 0., 0.])
            for u, v in zip(signs, q+t*delta):
                z = mult(z, qe(u*v))
            return 1-z[0]
        h = 2.e-5
        der = (action(-2*h)-8*action(-h)+8*action(h)-action(2*h))/(12*h)
        err.append(abs(der-sin(signs@c)*(signs@delta@X)))
        # A zero-curl tangent can still have a negative single-face Hessian.
        delta[3] = delta[0]+delta[1]-delta[2]
        d2 = (action(h)+action(-h)-2*action(0))/h**2
        negative += int(d2 < -.001)
    check(max(err) < 5.e-10 and negative > 0, 'first variation or Hessian foil')
    return {'maxError': max(err), 'negativeUnrestricted': negative}


if __name__ == '__main__':
    print(json.dumps(dict(relative=[direct(n) for n in (1, 2, 3, 5, 7)],
                          heat=[kernel(N) for N in (12, 24, 48, 96, 384, 1536)],
                          patches=[patch(n) for n in (12, 23, 36, 48)],
                          group=paths(), radial=losses(), derivatives=hessian()),
                     indent=2, allow_nan=False))
