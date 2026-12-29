#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Falsification tests for allwords.tex.

Exact finite counts, analytic contacts and transfer tests.
Standalone with Python, NumPy and SciPy. No numerical evidence
is needed for the infinite hierarchy or the large-order limit.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import cosh, exp, factorial, pi, sinh, sqrt
import json

import numpy as np
from scipy.integrate import quad

rng = np.random.default_rng(42130)


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def cycles(idx):
    # idx[i]==i denotes an empty choice.  Every other vertex has
    # one outgoing edge.  Prune leaves and count residual cycles.
    alive = {j for j in range(len(idx)) if idx[j] != j}
    while True:
        new = {idx[i] for i in alive} & alive
        if alive == new:
            break
        alive = new
    count = 0
    while alive:
        start = next(iter(alive))
        i = start
        while i in alive:
            alive.remove(i)
            i = idx[i]
        check(i == start, 'residual cycle')
        count += 1
    return count


def graphs(m=6):
    # Exact directed-graph test, D=4 and b=1/3.
    hist = [0]*(m//2+1)
    total = 0
    unbroken = 0
    weights = [[Q(9, (i-j)**2) if i != j else Q(1)
                for j in range(m)] for i in range(m)]
    for idx in product(range(m), repeat=m):
        c = cycles(idx)
        check(c*2 <= m, 'short cycle count')
        hist[c] += 1
        w = Q(1)
        for i, j in enumerate(idx):
            w *= weights[i][j]
        total += w*9**c
        unbroken += w
    fact = Q(1)
    for row in weights:
        fact *= sum(row)
    check(fact == unbroken and total <= fact*9**(m//2), 'factorization')
    check(hist[-1] == factorial(m)//(2**(m//2)*factorial(m//2)), 'pair cycles')
    return [hist, float(total/fact/9**(m//2))]


def planar_integrals():
    # A mutual pair has integral of order b^(2-2D), thus
    # saturates the one-power gain per vertex in this estimate.
    out = []
    for D in (3.125, 4., 4.875):
        err = 0.
        for b in (.25, .0625, .015625):
            for k in (1, 2):
                val = quad(lambda u: 2*pi*u*(b*b+u*u)**(-D*k/2),
                           0., np.inf, epsrel=1.e-11)[0]
                ref = 2*pi/(D*k-2)*b**(2-D*k)
                err = max(err, abs(val/ref-1))
        check(err < 2.e-9, 'area power')
        out.append([D, err])
    return out


def spectral_cone():
    # A positive off-cone atom makes imaginary-space growth exponential.
    times = np.arange(1., 41.)
    b = .88
    rates = []
    for E, p in [(1.01, 1.), (2., -2.), (.9, -1.75)]:
        u = np.logaddexp(b*times*p, -b*times*p)-np.log(2)-times*E
        rates.append(float(u[-1]/times[-1]))
    check(max(rates[:2]) < 0 < rates[2], 'outside the cone')
    # The spectator average must remove no invariant excited sector:
    # a mode untouched by differences has to pass the displacement test.
    l = np.arange(1000.)
    wave = np.exp(2j*pi*l/10)
    check(abs(wave.mean()) < 1.e-12 and abs(np.diff(wave, n=5)).max() > .05,
          'filter complement')
    check(np.max(abs(np.diff(np.ones(20), n=5))) == 0
          and abs(exp(-1)-exp(-2)) > .2, 'invariant foil')
    return rates


def transfer():
    # Compute both sides of the complex reflection identity with
    # noncommuting fields, arbitrary on-cone atom momenta, and real tests.
    n = 9
    p = rng.uniform(-1.7, 1.7, size=n)
    p[0] = 0
    E = np.hypot(p, rng.uniform(.1, 1., size=n))
    E[0] = 0
    fields = rng.normal(size=(4, n, n))/sqrt(n)
    fields += fields.swapaxes(1, 2)
    words = []
    for j in range(6):
        times = np.cumsum(rng.uniform(.2, .7, size=3))
        words.append(list(zip(times, rng.normal(size=3), rng.integers(4, size=3))))
    largest = 0.
    least = np.inf
    bad = 0.
    for eta in (-3., -.35, 0., .84, 2.5):
        c, s = cosh(eta), sinh(eta)
        Ep, pp = c*E+s*p, s*E+c*p
        a = .045*exp(-abs(eta))
        d = np.exp(-a*E)
        B = d[None, :, None]*fields*d[None, None, :]
        check(np.min(Ep-exp(-abs(eta))*E) > -1.e-10, 'tilted heat')

        def vector(word):
            u = np.eye(n, dtype=complex)[0]
            for j in range(len(word)-1, -1, -1):
                t, x, k = word[j]
                dt = t-word[j-1][0] if j else t
                dx = x-word[j-1][1] if j else x
                u = np.exp(-dt*Ep+1j*dx*pp+(2 if j else 1)*a*E)*(B[k]@u)
            return u

        def concat(f, g, correct=True):
            word = [(-t, x if correct else -x, k) for t, x, k in reversed(f)]+g
            out = np.eye(n, dtype=complex)[0]
            for j, (t, x, k) in enumerate(word):
                if j:
                    dt, dx = t-word[j-1][0], x-word[j-1][1]
                    out *= np.exp(-(dt*c-1j*dx*s)*E+1j*(1j*dt*s+dx*c)*p)
                out = out@fields[k]
            return out[0]
        W = np.array([vector(f) for f in words])
        A = np.array([[concat(f, g) for g in words] for f in words])
        wrong = np.array([[concat(f, g, False) for g in words] for f in words])
        largest = max(largest, np.max(abs(A-W.conj()@W.T)))
        least = min(least, np.linalg.eigvalsh(A)[0])
        bad = max(bad, np.max(abs(wrong-wrong.conj().T)))
    check(largest < 2.e-10 and least > -1.e-10 and bad > .01, 'Gram identity')
    return list(map(float, [largest, least, bad]))


def convex():
    # Enumerate prefixes in which even the last increment can be
    # sustained under the final slope cap.
    def ok(step, slope):
        states = {(0, 0)}
        for j in range(1, 10):
            states = {(a+d, d) for a, delta in states
                      for d in range(delta, int(slope)+1, step)
                      if a+d <= slope*j}
        return len(states)
    counts = [ok(step, q) for step, q in ((8, Q(79, 10)), (4, Q(79, 10)), (8, Q(8)))]
    check(counts[0] == 1 < min(counts[1:]), 'diagonal and strict margin')
    # A mere pointwise strict bound cannot substitute for a fixed slope.
    foil = [8*max(0, j-1) for j in range(32)]
    check(all(foil[j] < 8*j and 2*foil[j] <= foil[j-1]+foil[j+1]
              for j in range(1, 31)) and foil[2] > 0, 'lack of fixed margin')
    return counts

def wick():
    # Sum normalized absolute pairings independently of the row estimate.
    rows = []
    for n in (4, 8, 12, 16, 20):
        z = rng.normal(size=(n, 4))*np.geomspace(.0008, 1., n)[:, None]
        dist = np.linalg.norm(z[:, None, :]-z[None, :, :], axis=2)
        np.fill_diagonal(dist, np.inf)
        d = np.minimum(dist.min(axis=1), 1.)
        M = (d[:, None]*d[None, :]/dist**2)**5
        row = M.sum(axis=1).max()

        @lru_cache(None)
        def pair(bits):
            if not bits:
                return 1.
            i = bits[0]
            return sum(M[i, j]*pair(tuple(k for k in bits[1:] if k != j)) for j in bits[1:])
        total = pair(tuple(range(n)))
        check(total <= row**(n//2)*(1+1.e-12) and row < 40, 'weighted pairings')
        rows.append([n, float(row), float(total)])
    return rows


def cutoff():
    # Absolute angle frequencies in the two frames coincide up to
    # the deterministic phase. The top sign flips only for 4 mod 8.
    angles = np.arange(128)*(2*pi/128)
    out = []
    for k in (4, 8, 12, 16):
        def coefficient(offset):
            # Evaluate a solid harmonic on each unit vector by complex power.
            y = (np.cos(angles+offset)+1j*np.sin(angles+offset))**k
            return np.fft.fft(y.real)[k]
        ratio = coefficient(pi/4)/coefficient(0)
        check(abs(ratio-(-1)**(k//4)) < 2.e-12, 'frame phase')
        out.append([k, float(ratio.real)])
    return out


def main():
    print(json.dumps(dict(graphs=graphs(), integration=planar_integrals(),
                          imaginary_space_rates=spectral_cone(), complex_gram=transfer(),
                          signed_frequency=cutoff(), convex_counts=convex(),
                          weighted_wick=wick(), status='PASS'), indent=2))


if __name__ == '__main__':
    main()
