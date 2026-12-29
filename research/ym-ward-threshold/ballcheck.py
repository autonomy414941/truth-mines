#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent finite checks for Wilson flow in a ball and the separated free signal.

Tests run in Python with NumPy and SciPy, with or without -O. The
Wilson tests concern the actual localized gradient, separately from
the exact Gaussian and Bessel projection tests.
"""
from itertools import combinations, product
from math import pi

import numpy as np
from scipy.linalg import expm
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import expm_multiply
from scipy.special import ive, roots_genlaguerre
from scipy.integrate import quad
import json

rng = np.random.default_rng(49311)
planes = list(combinations(range(4), 2))
origin = (0,)*4


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def step(x, j, s=1):
    return tuple(a+s*(i == j) for i, a in enumerate(x))


def reflect(x):
    return (-x[0], *x[1:])


def norm2(x):
    return sum(u*u for u in x)


def link(x, j, s):
    return ((x if s == 1 else step(x, j, -1), j), s)


def face(x, i, j, s, t):
    u = step(x, i, s)
    y = step(x, j, t)
    return (link(x, i, s), link(u, j, t), link(step(u, j, t), i, -s), link(y, j, -t))


def matrix_test(n):
    # A short test uses R=4 and a narrower cutoff than required.
    # Each active face lies strictly inside the radius by enumeration.
    def mobility(e):
        x, i = e
        v = norm2(step(x, i, .5))
        return float(v <= 4.)+.04*float(4. < v < 2.2**2)

    active = {(x, j) for x in product(range(-3, 4), repeat=4) for j in range(4)
              if mobility((x, j)) > 0}
    faces = {e: [face(e[0], e[1], j, 1, t)
                 for j in range(4) if j != e[1] for t in (-1, 1)] for e in active}
    E = {e for v in faces.values() for f in v for e, _ in f}
    V = {a for x, i in E for a in (x, step(x, i))}
    check(max(norm2(x) for x in V) < 4**2, 'strict ball')
    # Include one input outside so its independence can also be tested.
    outside = ((5, 0, 0, 0), 0)
    E = sorted(E)
    V = sorted(V)

    def unit():
        z = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        a, _ = np.linalg.qr(z)
        a[:, -1] /= np.linalg.det(a)
        return a

    U = {e: unit() for e in E}
    U[outside] = unit()
    g = {x: unit() for x in V}

    def multiply(B, path):
        m = np.eye(n, dtype=complex)
        for e, s in path:
            m = m@(B[e] if s > 0 else B[e].conj().T)
        return m

    def lie(m):
        a = (m-m.conj().T)/2
        return a-np.eye(n)*a.trace()/n

    def grad(B, e):
        return lie(sum(multiply(B, path) for path in faces[e]))

    # Direct directional derivative of the six faces containing one link.
    e = (origin, 1)
    A = lie(unit())

    def energy(t):
        W = U.copy()
        W[e] = expm(t*A)@U[e]
        return sum(1.-multiply(W, path).trace().real/n for path in faces[e])
    slope = (energy(1.e-5)-energy(-1.e-5))/2.e-5
    check(abs(slope-np.vdot(A, grad(U, e)).real/n) < 1.e-9, 'gradient')

    def evolve(B):
        W = B.copy()
        for e in sorted(active):
            W[e] = expm(-.016*mobility(e)*grad(B, e))@B[e]
        return W

    def gauge(B):
        return {(x, i): g[x]@B[x, i]@g[step(x, i)].conj().T for x, i in E}

    def flip(B):
        return {(x, j): B[reflect(step(x, j)), j].conj().T if j == 0
                else B[reflect(x), j] for x, j in E}

    def clover(B):
        vals = []
        for i, j in planes:
            f = sum(s*t*multiply(B, face(origin, i, j, s, t))
                    for s in (-1, 1) for t in (-1, 1))
            vals.append(lie(f/4.))
        return np.array(vals)

    W = evolve(U)
    U[outside] = unit()
    check(np.array_equal(clover(W), clover(evolve(U))), 'exterior independence')
    result = []
    for transform in (gauge, flip):
        u, v = transform(W), evolve(transform(U))
        error = max(np.linalg.norm(u[e]-v[e]) for e in E)
        check(error < 2.e-12, 'flow symmetry')
        check(abs(np.linalg.norm(clover(v))-np.linalg.norm(clover(W))) < 1.e-12,
              'clover scalar')
        result.append(float(error))
    check(np.linalg.norm(clover(W)-clover(U)) > 1.e-4, 'active evolution')
    return [n, len(E), len(V), *result]


def projection(L=6):
    # Periodic curl with four directions. Use the full projection
    # through the scalar Fourier inverse, and independent sparse flows.
    N = L**4
    shape = (L,)*4
    sites = list(product(range(L), repeat=4))

    def idx(x):
        return sum((q % L)*L**(3-i) for i, q in enumerate(x))
    row, col, val = [], [], []
    for h, (i, j) in enumerate(planes):
        for k, x in enumerate(sites):
            for p, s in face(x, i, j, 1, 1):
                row.append(h*N+k)
                col.append(p[1]*N+idx(p[0]))
                val.append(s)
    d = coo_matrix((val, (row, col)), shape=(6*N, 4*N)).tocsr()
    w = 4*sum(np.sin(pi*np.arange(L).reshape([L if i == j else 1 for j in range(4)])
                     / L)**2 for i in range(4))
    w[origin] = np.inf

    def project(u):
        f = d.T@u
        axes = (1, 2, 3, 4)
        b = np.fft.fftn(f.reshape((4, *shape, -1)), axes=axes)
        return d@np.fft.ifftn(b/w[None, ..., None], axes=axes).real.reshape(f.shape)

    def test(center, t):
        B = np.zeros((6*N, 6))
        m = np.zeros(4*N)
        for i in range(4):
            for k in (center, step(center, i, -1)):
                m[i*N+idx(k)] = 1
        for h, (i, j) in enumerate(planes):
            for s, u in product((0, -1), repeat=2):
                B[h*N+idx(step(step(center, i, s), j, u)), h] += .25
        A = d@diags(m)@d.T
        W = expm_multiply(-t*A, B)
        check(np.linalg.norm(project(project(B))-project(B)) < 1.e-12, 'P squared')
        check(np.linalg.norm(project(W-B)-(W-B)) < 1.e-12, 'flow increment')
        check(np.max(abs((W.T@project(W)-B.T@project(B)) -
                         (B.T@expm_multiply(-2*t*A, B)-B.T@B))) < 1.e-12, 'same ball')
        return B, W
    x, X = test(origin, .25)
    y, Y = test((L//2, 0, 0, 0), .63)
    check(np.max(np.abs(X.T@Y)) < 1.e-15, 'disjoint supports')
    bare = x.T@project(y)
    cross = X.T@project(Y)
    selfvar = X.T@project(X)
    check(np.max(abs(selfvar-selfvar[0, 0]*np.eye(6))) < 2.e-12,
          'clover variance')
    check(np.linalg.norm(bare) > 1.e-5, 'nonzero cross signal')
    err = np.max(abs(cross-bare))
    check(err < 1.e-12, 'separated signal')
    whole = expm_multiply(-.25*d@d.T, x)
    changed = np.linalg.norm(whole.T@project(y)-bare)
    check(changed > 1.e-5, 'nonlocal check')
    return [float(err), float(changed), float(selfvar[0, 0]), float(bare[0, 0])]


def clover_green(n, i, j):
    # Scalar lattice heat kernel is a product of scaled I Bessel functions.
    # Construct all shifted second differences including clover factors.
    terms = {}
    for s, t in product((-1, 0, 1), repeat=2):
        x = step(step((n, 0, 0, 0), i, s), j, t)
        w = (2-abs(s))*(2-abs(t))/16
        for k in (i, j):
            for m, f in ((0, 2), (-1, -1), (1, -1)):
                key = tuple(sorted(map(abs, step(x, k, m))))
                terms[key] = terms.get(key, 0.)+f*w
    keys = np.array(list(terms))
    co = np.array(list(terms.values()))

    def integrand(u):
        heat = np.prod(ive(keys, 2*u*n*n), axis=1)
        return (heat@co)*n**6
    res, err = quad(integrand, 0, np.inf, epsabs=2.e-9, epsrel=2.e-9, limit=90)
    check(err < 2.e-8, 'Bessel integral')
    return float(res*pi*pi)


def bessel():
    out = []
    for n in (8, 16, 32, 64, 128):
        e = clover_green(n, 0, 1)
        h = clover_green(n, 1, 2)
        check(e < 0 < h, 'electric and magnetic')
        check(max(abs(e+1), abs(h-1)) < 30/n**2, 'scaling check')
        out.append([n, e, h])
    return out


def nonlinear(d, lam):
    # Pair of correlated chi-squares, using their common negative
    # binomial gamma-mixture index instead of a Hermite expansion.
    shape = d//2
    x, w = roots_genlaguerre(96, shape-1)
    w = w/w.sum()
    H = w@((2*x/d-1)*np.tanh(2*x*lam))
    check(H > 0, 'second chaos')
    result = []
    for s in (.48, .18, .06, .01):
        prob = (1-s*s)**shape
        masses, means = [], []
        for k in range(108):
            y, u = roots_genlaguerre(96, shape+k-1)
            means.append((u/u.sum())@np.tanh(2*y*lam*(1-s*s)))
            masses.append(prob)
            prob *= (k+shape)/(k+1)*s*s
            if k > 8 and prob < 1.e-20:
                break
        check(abs(sum(masses)-1.) < 1.e-13, 'negative binomial tail')
        p, mu = np.array(masses), np.array(means)
        check(abs(p@mu-w@np.tanh(2*x*lam)) < 2.e-11, 'same marginal')
        cov = p@(mu-p@mu)**2
        lower = .5*d*(s*H)**2
        check(cov >= lower-1.e-12 and cov <= s*s, 'tanh inequality')
        result.append(float(cov/lower))
    check(abs(result[-1]-1.) < 2.e-4, 'quadratic limit')
    return [d, float(H), result]


def wick():
    # Coefficient extraction by polynomial interpolation for a bounded
    # variance range. The test here is a quadratic plus a quartic Hermite
    # polynomial, so the Gaussian contractions can be enumerated directly.
    from functools import lru_cache

    def coeff(n):
        C = rng.uniform(-.2, .2, (n, n))
        C = C+C.T
        np.fill_diagonal(C, 0.)

        @lru_cache(None)
        def hafnian(degrees):
            if not any(degrees):
                return 1.
            a = list(degrees)
            i = next(j for j in range(n) if a[j])
            a[i] -= 1
            val = 0.
            for j in range(n):
                if i != j and a[j]:
                    a[j] -= 1
                    val += (1+a[j])*C[i, j]*hafnian(tuple(a))
                    a[j] += 1
            return val

        count = 2*n+1
        y = np.zeros(count)
        for z in range(count):
            t = z/(2*n)
            for p in product((2, 4), repeat=n):
                y[z] += t**(sum(p)//2)*hafnian(p)
        coef = np.polynomial.polynomial.polyfit(np.linspace(0, 1, count), y, 2*n)
        check(max(abs(coef[:n])) < 1.e-7, 'centering and rank')
        check(abs(coef[n]-hafnian((2,)*n)) < 1.e-7, 'leading Wick term')
        return float(coef[n])
    return [coeff(n) for n in (2, 3, 4)]


if __name__ == '__main__':
    print(json.dumps(dict(wilson=[matrix_test(n) for n in (2, 3)],
                          projection=projection(), clover=bessel(),
                          tanh=[nonlinear(d, 1/d) for d in (18, 48, 84)],
                          chaos=wick()), indent=2, allow_nan=False))
