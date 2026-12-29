#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Checks for From a periodic heat test to a physical gap.

Python 3 with NumPy and mpmath. The rectangle constants and the
logarithm thresholds use exact integer and rational inequalities.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, log1p, pi, sqrt
import json
import random

import mpmath as mp
import numpy as np


def check(a, name):
    if not a:
        raise ArithmeticError(name)


def power_hi(x, a):
    """Prove an upper bound on x^a by integer bisection and powering."""
    check(isinstance(x, F) and isinstance(a, F) and x >= 0 and a > 0, 'power type')
    y = x**a.numerator
    d = a.denominator
    K = 10**20
    lo, hi = 0, K
    while F(hi, K)**d < y:
        hi *= 2
    while hi-lo > 1:
        j = (hi+lo)//2
        if F(j, K)**d < y:
            lo = j
        else:
            hi = j
    check(F(hi, K)**d >= y, 'power bound')
    return F(hi, K)


def table():
    lower = []
    cases = ((F(3, 2), F(1, 50), [100, 173, 309, 580], F(0), [5, 4, 12]),
             (F(3, 2), F(1, 50), [100, 173, 309, 580], F(1, 5), [95, 229, 583]),
             (F(4, 3), F('0.0165'), [100, 142, 204, 300], F(0), [9, 12, 36]))
    for y, x, C, h, expected in cases:
        q = y*(1-h)/2
        t = power_hi(x, y)
        for a, b, e in zip(C, C[1:], expected):
            B = F(b, 100)
            margin = (B-B**2*t/2-q*power_hi(B, 1/q)*power_hi(t, 1/q-1)
                      -(y+h/2)*F(a, 100))
            check(margin > F(e, 1000), 'margin')
            lower.append(float(margin))
    check(F('5.8')*power_hi(F('.02'), F(3, 2)) < F('.0165'), 'step 1')
    coeff = 3*power_hi(F('5.8'), F(4, 3))
    check(coeff < 32, 'step 2')
    for m, r in ((F('.02'), (10, 22, 50, 140)), (F('.01'), (10, 21, 44, 98))):
        for a, b in zip(r, r[1:]):
            z = F(b, 10)
            check(z-z*z*m >= F(a, 5), 'secondary')
    check((F('2.2')**2/2+F(25, 4)+F(196, 8))*F(16, 15) < 36, 'bulk cost')
    return {'margins': lower, 'coefficientUpper': float(coeff)}


def log_range(x):
    s = sum((-1)**(i+1)*x**i/i for i in range(1, 25))
    return s, s+x**25/25


def f_range(x):
    a, b = log_range(x)
    c, d = log_range(x*x)
    return a-d/2, b-c/2


def budget():
    r = F(1, 50)
    u, v = f_range(r)
    w, z = f_range(r*r)
    low = u-8*z
    hi = v-8*w
    check(F('.01640394711484956') < low < hi < F('.01640394711484957'), 'slack')
    check(F('.00034174889822603') < low/48 < hi/48 < F('.00034174889822604'),
          'one division')
    check(F('49.02627610949') < u/z < v/w < F('49.02627610950'), 'relative constant')
    # Relative ratio g and the sharp two-state threshold.
    f = lambda x: log1p(x)-.5*log1p(x*x)
    g = lambda x: f(x*x)/f(x)**2
    xs = np.geomspace(1.e-10, .5, 501)
    vals = [g(x) for x in xs]
    check(min(np.diff(vals)) > 0, 'elasticity')
    limit = f(.02)/f(.02**2)
    for j in range(12):
        L = 64*2**j
        w = exp(2*log(.02)/L)
        check(abs(f(w**(L//2))/f(w**L)-limit) < 2.e-9, 'sharp example')
    return dict(slack=float(low), allowance=float(low/48), sharp=limit,
                rate32=2*log(limit/32))


def spectra():
    # Random finite positive spectral lists with no fixed number of levels.
    rng = random.Random(7014)
    f = lambda x: log1p(x)-.5*log1p(x*x)
    n = 0
    for m in [1, 2, 5, 17, 148]:
        for _ in range(60):
            a = np.array([rng.random()**4 for _ in range(m)])
            x = rng.uniform(.00001, .5)
            a *= x/a.sum()
            d = log1p(a.sum())-.5*log1p(a@a)
            e = log1p(a@a)-.5*log1p((a*a)@(a*a))
            check(d+1.e-14 >= f(x) and e <= f(x*x)+1.e-14, 'moment comparison')
            n += 1
    # For fixed half-time excess the ratio E/x^2 has no positive lower bound.
    x = .02
    many = [log1p(x*x/m)-.5*log1p(x**4/m**3) for m in [1, 10, 10000]]
    check(many[-1]*9000 < many[0], 'many levels')
    return dict(lists=n, longerDefect=many)


def gaussian():
    # Check both phase choices using stable log-heat products.
    mp.mp.dps = 72
    a = float(sum(mp.mpf(int(k).bit_count() % 2)/2**(k+1) for k in range(210)))
    results = {}
    for name, alpha in [('third', 1/3), ('binary', a)]:
        data = []
        for L in [8, 16, 32, 64, 128]:
            fr = np.arange(L)/L
            mass = np.sin(pi*(fr[:, None]-sqrt(2)))**2+np.sin(pi*fr[None, :])**2
            omega, heat = 1.e10, 0.
            for p in fr:
                e = 2*np.arcsinh(64*np.sqrt(np.sin(pi*(p-alpha))**2+mass))
                omega = min(omega, e.min())
                heat -= 2*np.log1p(-np.exp(-.5*L*e)).sum()
            check(omega > 0 and heat < (.000022 if name == 'third' else .00824),
                  'massless foil')
            data.append((L, float(omega), float(np.expm1(heat))))
        results[name] = data
    # Independent real-space determinant against the one-oscillator formula.
    for k, omega in product([3, 4, 7, 12], [.27, 1.15, 4]):
        D = np.eye(k)
        L = 2*np.cosh(omega)*D-np.roll(D, 1, 0)-np.roll(D, -1, 0)
        check(abs(np.linalg.det(L)/(2*(np.cosh(k*omega)-1))-1) < 1.e-12, 'det')
    bound = 27*(1+16/3)**-8+125*16**-8*(1+1/32+1/64)
    check(2*bound/(1-bound) < .000022, 'uniform bound')
    return results


def rectangle():
    # An isotropic massive free field tests exchange independently of
    # the binary moment calculation, including odd spatial lengths.
    def modes(side, mass):
        ss = sum((np.sin(pi*np.arange(n)/n)**2).reshape(
            tuple(n if j == i else 1 for j in range(3))) for i, n in enumerate(side))
        return 2*np.arcsinh(np.sqrt(mass*mass/4+ss))
    def thermo(t, L, m):
        omega = modes(L, m)
        logtop = -.5*omega.sum()
        logheat = -np.log1p(-np.exp(-t*omega)).sum()
        return float(t*logtop+logheat), float(logtop), float(logheat)

    residual, rows = 0, []
    check(np.expm1(thermo(2, [5, 4, 6], 6)[2]) > .06, 'outside entry')
    for u, first, mass in [(2, (5, 4, 6), 8.6), (4, (9, 10, 12), 3.5),
                           (6, (13, 18, 21), 2), (8, (19, 21, 23), 1.5)]:
        initial = np.expm1(thermo(u, first, mass)[2])
        check(0 < initial < .02, 'entry')
        old = list(first)
        for t, target in [(3*u//2, [(3*s+1)//2 for s in first]),
                          (2*u, [2*s for s in first])]:
            for i in range(3):
                new = old.copy()
                new[i] = target[i]
                s = old[i]
                y = new[i]/s
                b = thermo(t, new, mass)
                a = thermo(t, old, mass)
                c = thermo(s, new, mass)
                d = thermo(new[i], old, mass)
                residual = max(residual, abs(c[0]-d[0])/abs(d[0]))
                check(b[0] <= y*a[0]+1.e-8 and
                      b[2]-t/s*c[2] <= y*a[2]+1.e-9, 'one side')
                check(-1.e-8 <= s*(y*a[1]-b[1]) <= c[2]+1.e-8, 'pressure loss')
                old = new
        last = np.expm1(thermo(2*u, old, mass)[2])
        check(last < 32*initial**2, 'quadratic propagation')
        rows.append((u, float(initial), float(last/initial**2)))
    check(residual < 3.e-14, 'axis symmetry')
    return {'exchangeResidual': residual, 'cases': rows}


def normalization():
    # Verify both the differentiation and 48L^4 factors on an exactly
    # soluble normalized local face model. For each fixed pair ij there
    # is an independent Z/2 gauge field on each coordinate plane.
    # The only closed sets within a plane are the empty and full set.
    mp.mp.dps = 55
    def logZ(b, s, t):
        v = s**3*t
        h = mp.tanh(b)
        return (6*v*mp.log(mp.cosh(b))+3*s*t*mp.log1p(h**(s*s))+
                3*s*s*mp.log1p(h**(s*t)))

    def mean(b, s, t):
        x = mp.tanh(b)
        def p(n):
            return x+(1-x*x)*x**(n-1)/(1+x**n)
        return (p(s*s)+p(s*t))/2

    def F2(b, s, t):
        return logZ(b, s, t)-logZ(b, s, 2*t)/2

    out = []
    for L in (4, 6, 8):
        a = mp.mpf('1.17')
        v = mp.mpf('1.31')
        f = lambda b, s: mean(b, s, L)-mean(b, s, 2*L)
        scaled = 48*L**4*(mp.quad(lambda b: f(b, 2*L), [0, v])
                          -mp.quad(lambda b: f(b, L), [0, a]))
        true = F2(v, 2*L, L)-8*F2(a, L, L)
        wrong = F2(v, 2*L, L)-8*F2(a, L, L//2)
        check(abs(scaled-true) < mp.mpf('1e-42'), 'signed normalization')
        check(abs(scaled-wrong) > mp.mpf('.00001'), 'half-time denominator foil')
        out.append((L, float(scaled), float(wrong)))
    return out


if __name__ == '__main__':
    print(json.dumps(dict(rectangles=table(), constants=budget(), traces=spectra(),
                          massless=gaussian(), massive=rectangle(), signed=normalization()),
                     allow_nan=False, indent=2))
