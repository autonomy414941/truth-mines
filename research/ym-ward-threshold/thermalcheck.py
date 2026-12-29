#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Numerical falsification tests for the Wilson cylinder comparison.

Runs without the other notes. Requires Python, NumPy and SciPy.
No simulated partition functions enter the analytic error bounds.
"""
from itertools import combinations, product
from math import cos, exp, log, pi, sin, sqrt
import json

import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre

rng = np.random.default_rng(178257)


def check(value, message):
    if not value:
        raise ArithmeticError(message)


def inc(x, i):
    return tuple(a+(j == i) for j, a in enumerate(x))


def cylinder(r, T, h):
    # Build a completely gauge-fixed precision from the *face* equations.
    g = len(h)
    vertices = list(product(range(r), repeat=3))
    N = len(vertices)
    edges = [(x, i) for x in vertices for i in range(3) if x[i]+1 < r]
    E = len(edges)
    tree = {e for e in edges if not any(e[0][e[1]+1:])}
    check(len(tree) == N-1, 'tree')
    slots = [(t, e) for t in range(T) for e in edges if t or e not in tree]
    slots += [('v', x) for x in vertices[1:]]
    col = {s: slice(i*g, (i+1)*g) for i, s in enumerate(slots)}
    check(len(col) == T*E, 'rank')
    rows = []
    I = np.eye(g)

    def face(*items):
        a = np.zeros((g, g*E*T))
        for t, e, m in items:
            if (t, e) in col:
                a[:, col[t, e]] += m
        rows.append(a)
    for t in range(T):
        for x in vertices:
            for i, j in combinations(range(3), 2):
                if max(x[i], x[j])+1 < r:
                    face((t, (x, i), I), (t, (inc(x, i), j), I),
                         (t, (inc(x, j), i), -I), (t, (x, j), -I))
        for e in edges:
            if t < T-1:
                face((t, e, -I), (t+1, e, I))
            else:
                x, i = e
                face((t, e, I), (0, e, -h), ('v', inc(x, i), I), ('v', x, -I))
    D = np.vstack(rows)
    A = D.T@D
    direct = 2*np.log(np.diag(np.linalg.cholesky(A))).sum()
    pos = 0
    twist = 0
    wrong = 0
    for n in vertices[1:]:
        omega = 2*np.arcsinh(np.linalg.norm(np.sin(pi*np.array(n)/(2*r))))
        m = np.count_nonzero(n)-1
        q = exp(-T*omega)
        add = g*T*omega+2*np.linalg.slogdet(I-q*h)[1]
        pos += m*add
        twist += m*(np.linalg.slogdet(I-q*h)[1]-g*log(1-q))
        wrong += 2*add
    check(abs(direct-pos) < 2.e-8, 'twisted determinant')
    check(abs(wrong-direct) > 10, 'exceptional faces matter')
    check(twist >= -1.e-12, 'holonomy cost')
    if np.linalg.norm(h-I) == 0:
        diag = np.diag(np.linalg.inv(A))
        for (t, e), c in col.items():
            check(max(diag[c]) <= (3*r*T if t == 'v' else 3*r+T)+1.e-9,
                  'open cylinder variance')
    return [r, T, g, g*E*T, float(direct-pos), float(wrong-direct), float(twist)]


def twisted_phases():
    lower = np.inf
    worst = 0.
    for T, w, theta in product([4, 5, 8, 19], [.02, .42, 1.3], [.12, 2.44, pi]):
        z = (2*pi*np.arange(T)+theta)/T
        y = np.log(2*np.cosh(w)-2*np.cos(z)).sum()
        q = exp(-w*T)
        d = log(abs(1-q*np.exp(1j*theta)))
        worst = max(worst, abs(y-(T*w+2*d)))
        if q > 1.e-7:
            lower = min(lower, (d-log(1-q))/(2*q*(1-cos(theta))))
    check(worst < 4.e-11 and lower > .25, 'twist factors')
    penalty = np.inf
    for r, T in [(4, 4), (11, 7), (36, 4), (39, 39)]:
        n = np.indices((r,)*3)
        m = np.maximum(np.count_nonzero(n, axis=0)-1, 0)
        q = np.exp(-T*2*np.arcsinh(np.linalg.norm(np.sin(n*pi/(2*r)), axis=0)))
        q[0, 0, 0] = 0.
        for theta in (.05, 1.4, pi):
            s = 2*(1-cos(theta))
            c = .5*np.sum(m*np.log1p(s*q/(1-q)**2))
            penalty = min(penalty, c*(T/r)**3/s)
    check(penalty >= exp(-pi*sqrt(3))/16, 'volume penalty')
    return list(map(float, [worst, lower, penalty]))


def seam():
    # Noncommuting SU(3) matrices, v_y on a larger scale than its increment.
    def random():
        m = rng.normal(size=(3, 3))+1j*rng.normal(size=(3, 3))
        m -= m.conj().T
        m -= np.trace(m)*np.eye(3)/3
        return m/np.linalg.norm(m)
    scale = []
    wrong = []
    for _ in range(20):
        a, u, v, w = [random() for _ in range(4)]
        h = expm(2*random())
        for T in (4, 13, 55):
            y = T*v
            x = y+w
            c = a-h@u@h.conj().T-w
            errors = []
            for b in (2.**24, 2.**28, 2.**32):
                t = 1/sqrt(b)
                chord = (expm(a*t)-expm(x*t)@h@expm(u*t)@h.conj().T@expm(-y*t))/t
                errors.append(np.linalg.norm(chord-c))
                wrong.append(np.linalg.norm(chord-(a-u-w)))
            scale.extend([errors[-1]/T/t, errors[0]/(16*T*t)])
            check(abs(errors[0]/errors[-1]-16) < 1., 'first order remainder')
    check(max(scale) < 4. and max(wrong) > 1., 'retaining Ad h')
    return [float(max(scale)), float(max(wrong))]


def sphere():
    # Discrete positive Gram complement, with explicitly smoothed sinusoid.
    worst = -np.inf
    foil = -np.inf
    for b in (.5, 2., 12., 80.):
        v = np.linspace(-1., 1., 16)
        k = np.exp(-.5*b*(v[:, None]-v[None, :])**2)
        f = np.sin(v)*exp(-.5/b)
        for _ in range(8):
            a = rng.uniform(size=(len(v), 6))
            p = k*(a@a.T)
            for t in (-1., .5, 1.2, 3.):
                def deficit(j):
                    return log(np.sum(j*np.exp(t*(f[:, None]-f[None, :])))/j.sum())-t*t/2/b
                worst = max(worst, deficit(p))
                foil = max(foil, deficit(np.fliplr(np.eye(len(v)))))
    check(worst < 0 and foil > .5, 'PSD needed')
    return [worst, foil]


def pressure(T, n=78):
    # Lattice integral on a tensor grid, using k=q/T, with a tail cutoff.
    x, w = roots_legendre(n)
    half = min(pi*T, 46.)/2
    x = (x+1)*half
    w = w*half
    a = np.sin(x/(2*T))**2
    norm = a[:, None, None]+a[None, :, None]+a[None, None, :]
    y = -np.log(-np.expm1(-2*T*np.arcsinh(np.sqrt(norm))))
    c = 2*np.einsum('ijk,i,j,k->', y, w, w, w)/pi**3
    return [T, float(c), float(c-pi*pi/45)]


def main():
    direct = []
    for r, T, g, theta in [(2, 4, 1, 0), (2, 5, 3, .9), (3, 4, 2, 2.6),
                           (3, 5, 3, 0), (3, 4, 3, pi)]:
        h = np.eye(g)
        if theta:
            h[:2, :2] = [[cos(theta), -sin(theta)], [sin(theta), cos(theta)]]
        direct.append(cylinder(r, T, h))
    coeff = [pressure(T) for T in [4, 8, 16, 32, 64, 128, 256]]
    check(all(x[1] > y[1] for x, y in zip(coeff, coeff[1:])), 'thermal convergence sample')
    check(abs(coeff[-1][2]) < 2.e-5, 'two polarizations')
    print(json.dumps(dict(tree_cylinder=direct, phase_tests=twisted_phases(),
                          seam_remainder_and_untwisted_foil=seam(),
                          mgf_log_deficit_and_indefinite_foil=sphere(),
                          scaled_pressure_per_color=coeff, status='PASS'), indent=2))


if __name__ == '__main__':
    main()
