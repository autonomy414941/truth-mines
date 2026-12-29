#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent checks for A separated lattice pair and its continuum signal.

Python with NumPy and SciPy. Exhaustive finite-volume examples, direct
spectral and numerical integration checks. The inequalities in the
paper are analytic results, not extrapolations from the samples.
"""
from itertools import product
from math import exp, log, sqrt, pi, comb, asin
import json

import numpy as np
from scipy.integrate import quad
from scipy.special import k1e

rng = np.random.default_rng(92747)


def check(truth, what):
    if not truth:
        raise ArithmeticError(what)


def spin(n, skew, b):
    # Sites t,x in a fundamental rectangle. The second half of
    # the cut is pointwise fixed only with the skew identification.
    s = 2*n
    t = n if skew else s
    shift = n if skew else 0
    sites = list(product(range(t), range(s)))

    def idx(i, j):
        a, r = divmod(i, t)
        return s*r+(j-a*shift) % s
    refl = [idx(-j, -i) for i, j in sites]
    pos = [k for k, z in enumerate(sites) if 0 < sum(z) % s < n]
    edge = [k for k, z in enumerate(sites) if sum(z) % n == 0]
    check(all(refl[refl[k]] == k for k in range(len(sites))), 'involution')
    check(all(refl[k] == k for k in edge) == skew, 'glide')
    size = 1 << len(sites)
    a = np.arange(size)[:, None]
    bits = (a >> np.arange(len(sites))) & 1
    x = 2*bits-1
    energy = sum(x[:, idx(i, j)]*(x[:, idx(i+1, j)]+x[:, idx(i, j+1)])
                 for i, j in sites)
    w = np.exp(b*energy)
    z = w.sum()
    w /= z
    d = 1 << len(pos)
    # Test the full matrix on indicator functions of the open side.
    wts = 1 << np.arange(len(pos))
    left = bits[:, pos]@wts
    right = bits[:, [refl[k] for k in pos]]@wts
    matrix = np.bincount(d*left+right, weights=w, minlength=d*d).reshape(d, d)
    check(np.max(abs(matrix-matrix.T)) < 2.e-12, 'reflection identity')
    ev = np.linalg.eigvalsh(matrix)
    check(ev[0] > -1.e-12 if skew else ev[0] < -1.e-5, 'plane positivity')
    # Independent transfer trace in the original coordinates.
    rows = np.array(list(product([1, -1], repeat=s)))
    h = (rows*np.roll(rows, 1, axis=1)).sum(axis=1)
    P = np.exp(b*(rows@rows.T+.5*(h[:, None]+h[None, :])))
    T = np.linalg.matrix_power(P, t)
    turn = np.all(rows[:, None] == np.roll(rows, shift, axis=1)[None, :], axis=2)
    check(abs(T[turn].sum()/z-1) < 4.e-12, 'partition shifted axial')
    return [int(size), float(ev[0]), float(z)]


def insert():
    maximum = 0
    for a in range(2, 7):
        d = 2*a
        shift = np.roll(np.eye(d), a, axis=1)
        for _ in range(12):
            X = rng.exponential(size=(d, d))
            M = X@X.T
            P = M+shift@M@shift
            P += np.eye(d)*rng.uniform(.1, 60*d)
            eig, vec = np.linalg.eigh(P)
            P /= eig[-1]
            eig /= eig[-1]
            omega = vec[:, -1]
            q = int(rng.integers(1, 6))
            n = int(rng.integers(2*q+1, 2*q+8))
            W = rng.uniform(-1, 1, (d, d))*np.linalg.matrix_power(P, q)
            W = (W+shift@W)/2 if q == 3 else W
            z = np.trace(W@np.linalg.matrix_power(P, n-q)@shift)
            y = omega@W@omega
            x = (eig[:-1]**n).sum()
            rhs = sqrt(x*(1+x))
            check(abs(z-y) <= rhs+5.e-13, 'insert')
            if rhs > 1.e-8:
                maximum = max(maximum, abs(z-y)/rhs)
    return float(maximum)


def pure():
    residual = 0
    for m, p in product((0, 1, 5, 17, 32, 84), range(1, 8)):
        V = np.linalg.qr(rng.normal(size=(20, 20)))[0]
        P = V@np.diag(np.linspace(0, 1, 20))@V.T
        powp = np.linalg.matrix_power
        diff = sum((-1)**(p-j)*comb(p, j)*powp(P, m+j) for j in range(p+1))
        value = np.linalg.norm(diff, ord=2)
        exact = (m/(m+p))**m*(p/(m+p))**p
        check(value <= exact+4.e-13, 'difference envelope')
        residual = max(residual, value-exact)
    # The best axis and its three same-sign diagonals are a
    # unimodular basis. Check both the angle and the inverse stencil.
    count = 0
    for v in product(range(-3, 4), repeat=4):
        if not any(v):
            continue
        s = np.where(np.array(v) < 0, -1, 1)
        e = np.diag(s)
        i = np.argmax(np.abs(v))
        basis = np.stack([e[i] if j == i else e[i]+e[j] for j in range(4)])
        check(abs(round(np.linalg.det(basis))) == 1, 'unimodular')
        check(np.min(basis@v) >= np.linalg.norm(v)/2, 'projection')
        check(np.max(np.abs(np.linalg.inv(basis)).sum(axis=1)) <= 2, 'two steps')
        count += 1
    return [count, residual]


def foil():
    q = exp(-.4)
    pts = [(1, 0), (2, -1)]
    def cross(x, y):
        delta = [x[1]+y[0], x[0]+y[1]]
        return q**sum(map(abs, delta))/16 if 0 in delta else 0.
    m = np.array([[cross(x, y) for x in pts] for y in pts])
    check(abs(np.linalg.eigvalsh(m)[0]+q*q/16) < 1.e-13, 'line foil')
    return float(np.linalg.eigvalsh(m)[0])


def radial():
    # Direct energy quadrature, compared against the Bessel expression.
    def kernel(r, m):
        val = quad(lambda y: exp(-y)*sqrt(y*y+2*m*r*y), 0., np.inf,
                   epsabs=3.e-12, epsrel=3.e-12)[0]
        compare = m*r*k1e(m*r) if m else 1.
        check(abs(val-compare) < 2.e-10, 'K1 formula')
        return exp(-m*r)*val/r**2
    rho = .42
    cases = []
    for m in (0., .0001, .2, 1.8, 5.4):
        y = np.array([kernel(float(r), m) for r in np.geomspace(.89, 7., 40)])
        r = np.geomspace(.89, 7., 40)
        check(max(np.diff(y*r**2)) < 1.e-11, 'radius')
        check(max(np.diff(y*r**1.5*np.exp(m*r))) < 1.e-11, 'gap factor')
        times = np.array([.44, .7, 1., 1.8])
        gram = np.array([[kernel(t+s, m) for t in times] for s in times])
        ev = np.linalg.eigvalsh(gram)
        check(ev[0] >= -1.e-12, 'shifted Gram')
        cases.append([m, float(y[-1]/y[0]), float(ev[0])])
    # A normalized uniform four-ball source has v=4/(3*4*pi^2)
    # by Newton's theorem. Use radial quadrature as an independent check.
    u = quad(lambda t: 4*t**3*(t*t+2*(1-t*t)), 0, 1)[0]
    check(abs(u-4/3) < 1.e-12, 'ball self energy')
    v = u/(4*pi*pi)
    sig = [2/pi*asin(rho*rho/(4*pi*pi*v*r*r))*r*r/rho**2
           for r in (1., 4., 16., 64.)]
    check(abs(sig[-1]-1.5/pi) < 1.e-9, 'sharp power')
    return cases, sig


if __name__ == '__main__':
    print(json.dumps(dict(skew=[spin(2, True, .33), spin(3, True, .27)],
                          ordinary=spin(2, False, .33), insertion=insert(),
                          basis=pure(), lines=foil(), radial=radial()),
                     allow_nan=False, indent=2))
