#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent tests of the two-mirror rigidity calculation.

Uses exact rational arithmetic, SymPy, NumPy and SciPy. Does not
assume a continuum limit or perform a fit to lattice data.
"""
import json
from fractions import Fraction as Q
from math import comb, factorial, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import beta, gamma
import sympy as sp


def check(p, label):
    if not p:
        raise ArithmeticError(label)


def gram(n, sign, step=Q(1, 2000)):
    # Time-one spatial slice at s=6, A=1, B=1/400.
    # Exact nth difference quadratic form divided by its radial counterpart.
    pure = Q()
    angular = Q()
    for j in range(-n, n+1):
        z = (j*step)**2
        c = (-1)**abs(j)*comb(2*n, n+j)/(1+z)**3
        pure += c
        angular += c*(1-8*z/(1+z)**2)
    check(pure > 0, 'radial Gram norm')
    return 1 + sign*angular/(400*pure)


def taylor():
    rows = []
    for n in [1, 5, 15, 22, 23, 24, 40]:
        a, b = gram(n, 1), gram(n, -1)
        target = 1-Q(1, 400)*(1+Q(8*n*(n+3), 12))
        check(a > 0 and (b < 0) == (target < 0), 'finite Gram sign')
        check(abs(b-target) < Q(1, 100), 'Taylor comparison')
        rows.append([n, float(a), float(b), float(target)])
    check(gram(23, -1) > 0 > gram(24, -1), 'first sampled failure')
    return rows


def charts():
    # Continue the candidate modes into the overlap in the time variable.
    high = 0.
    for s in (4.37, 6.5, 7.999):
        for a in np.linspace(pi*.26, pi*.49, 15):
            for b in np.linspace(-2.5, 2.5, 15):
                theta = a+1j*b
                u = 1+.05*np.cos(4*theta)
                for shift, sign in ((0, 1), (pi/4, -1)):
                    t = theta-shift
                    z = 1/np.tan(t)
                    check(z.real > 0, 'chart domain')
                    value = ((1+z*z)**(-s/2) *
                             (1+sign*.05*(1-8*z*z/(1+z*z)**2)) *
                             np.sin(t)**(-s))
                    high = max(high, abs(value-u)/(1+abs(u)))
    check(high < 1.e-9, 'angle branch')
    return float(high)


def endpoint():
    # Harmonic projection by solving the homogeneous polynomial Laplacian.
    x = sp.symbols('x0:4')
    r2 = sum(v*v for v in x)
    H = sum(v**4 for v in x)-r2**2/2

    def lap(g):
        return sum(sp.diff(g, v, 2) for v in x).expand()
    check(lap(H) == 0, 'harmonic spin four')
    # Δ(r^(2j) f_(8-2j)) has first coefficient 4j(9-j) in d=4.
    term = H**2
    Y = term
    for j in range(1, 5):
        term = -lap(term)/(4*j*(9-j))
        Y += r2**j*term
    Y = Y.expand()
    check(lap(Y) == 0 and Y.subs(dict(zip(x, [1, sp.I, 0, 0]))) == 4,
          'eighth harmonic')
    # Instead of the projection formula, repeatedly differentiate r^-2.
    def derivative(indices):
        poly = sp.Integer(1)
        for order, i in enumerate(indices, 1):
            poly = (r2*sp.diff(poly, x[i])-2*order*x[i]*poly).expand()
        return poly
    differentiated = sum(derivative([i]*4+[j]*4) for i in range(4) for j in range(4))
    check((differentiated-2**8*factorial(8)*Y).expand() == 0, 'separated leading term')
    samples = [Y.subs(dict(zip(x, a))) for a in
               ([1, 0, 0, 0], [sp.sqrt(2)/2]*2+[0]*2, [sp.Rational(1, 2)]*4)]
    check(len(set(samples)) > 1, 'anisotropic endpoint')
    return list(map(str, samples))


def spectral():
    # Gaussian foils. Momentum q in the first two coordinates is
    # perpendicular to the diagonal normal. Here m=1.
    rng = np.random.default_rng(17361)
    q, u, v = rng.normal(size=(3, 1500))
    E = np.sqrt(1+q*q+u*u+v*v)
    axial = E**4+q**4+u**4+v**4
    dia = (E**4-6*E**2*q**2+q**4)/2+u**4+v**4
    direct = ((1j*E+q)/sqrt(2))**4+((1j*E-q)/sqrt(2))**4+u**4+v**4
    check(np.max(abs(dia-direct)) < 1.e-9, 'tilted residues')
    check(axial.min() > 0 and dia.min() < -1., 'axis foil')
    # Direct signed sums for a positive-time packet of different offsets.
    weights = (np.exp(-.4*E)-np.exp(-.8*E))**2/(2*E)
    check((weights*(dia-.5)**2).min() >= 0 and (weights*dia).min() < 0,
          'sign repair by H squared')
    return [float(axial.min()), float(dia.min()), float(np.min((dia-.5)**2))]


def spectator(s, n=10):
    # Heat representation of r^-8, testing spectral Gaussian
    # |fhat(k)|^2 = k_1^(2n) exp(-|k|^2/2). Divide out (2n)!/n!.
    # Independent quadrature: Mellin radial integral at fixed heat time,
    # then heat time in logarithmic coordinates.
    def integrand(log_u):
        u = np.exp(log_u)
        f = (u/(1+2*u))**n/(1+2*u)
        radial = quad(lambda q: q**(s-1)*np.exp(-q*q),
                      0., np.inf, epsabs=1.e-12)[0]*u**(-s/2)
        return np.exp(4*log_u)*f*radial/6
    numeric = quad(integrand, -15., 155., epsabs=1.e-13, limit=200)[0]
    a = n+4-s/2
    exact = gamma(s/2)*beta(a, s/2-3)/(12*2**a)
    check(abs(numeric/exact-1) < 2.e-8, 'Mellin spectator weight')
    return [s, float(numeric), float(numeric/exact-1)]


def main():
    print(json.dumps(dict(two_frame_gram=taylor(), overlap_error=charts(),
                          harmonic_8=endpoint(), transfer_residues=spectral(),
                          smeared_r_minus_8=[spectator(s) for s in [6.4, 7., 7.91]],
                          status='PASS'), indent=2))


if __name__ == '__main__':
    main()
