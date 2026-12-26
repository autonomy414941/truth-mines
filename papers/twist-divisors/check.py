#!/usr/bin/env python3
"""Finite diagnostics for the degree-forty construction. Python standard library.

Run without -O. These tests do not certify the fixed point or take limits.
Order, conjugation, normalization and sign errors have negative controls.
"""
from cmath import exp, log
from fractions import Fraction as F
from itertools import product
from math import comb, cos, factorial, sin, expm1, gcd, lcm, log as ln, pi, sinh, sqrt, tau


def characters(q):
    """Generate characters by extending one generator at a time in Q/Z."""
    units = [j for j in range(q) if gcd(j, q) == 1]
    identity = 1 % q
    group = [{identity: F(0)}]
    for x in units:
        if x in group[0]:
            continue
        powers = [identity]
        y = x
        while y not in group[0]:
            powers.append(y)
            y = x * y % q
        # x^k = y in the previous subgroup. Each kth root gives one extension.
        k = len(powers)
        group = [
            {u * v % q: (b + j * (a[y] + i) / k) % 1
             for u, b in a.items() for j, v in enumerate(powers)}
            for a in group for i in range(k)
        ]
    assert len(group) == len(units)
    for a in group:
        # A character factors modulo d iff it kills the kernel on units.
        if any(q % d == 0 and all(b == 0 for j, b in a.items() if (j-1) % d == 0)
               for d in range(1, q)):
            continue
        yield tuple(a.get(j) for j in range(q))


def value(a, n):
    h = a[n % len(a)]
    return 0j if h is None else exp(1j * tau * float(h))


def check_characters():
    labels = [a for q in range(1, 41) for a in characters(q)]
    phases = {}
    real = []
    for a in labels:
        q = len(a)
        g = sum(value(a, j) * exp(1j * tau * j / q) for j in range(q)) / sqrt(q)
        phases[a] = g
        assert abs(abs(g) - 1) < 1e-13
        if all(t is None or t.denominator <= 2 for t in a):
            real.append(a)
            assert abs(g ** 16 - 1) + abs(g ** 24 - 1) < 1e-12
    wrong_phase = 0
    for a, g in phases.items():
        dual = tuple(None if t is None else -t % 1 for t in a)
        assert abs(phases[dual] ** 40 - (g ** 40).conjugate()) < 1e-12
        assert abs((-g**16) * (-g**24) - g**40) < 1e-13
        wrong_phase += abs(phases[dual] ** 40 - g ** 40) > 0.5
    assert wrong_phase and real[0] == (F(0),)
    # Inspect the coefficient of the pole in every pair with small conductor.
    small = [a for a in labels if len(a) <= 14]
    wrong_diagonal = 0
    for a, b in product(small, repeat=2):
        q = lcm(len(a), len(b))
        pairs = [(value(a, n), value(b, n)) for n in range(q) if gcd(n, q) == 1]
        mean = sum(x * y.conjugate() for x, y in pairs) / len(pairs)
        assert abs(mean - (a == b)) < 1e-13
        wrong_diagonal += abs(sum(x*y for x, y in pairs)/len(pairs) - (a == b)) > 0.5
    assert wrong_diagonal
    print(len(labels), "primitive characters,", len(small)**2, "ordered pairs")
    return real[:12]


def spectrum(m, t):
    def f(x):
        return cos(m*x/2) - t*cos((m/2-1)*x)
    roots = []
    for j in range(m):
        lo, hi = tau*j/m, tau*(j+1)/m
        assert f(lo) * f(hi) < 0
        for _ in range(57):
            mid = (lo+hi)/2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        x = exp(1j * mid)
        assert abs(1 - t*x - t*x**(m-1) + x**m) < 5e-14
        assert abs(-t - (m-1)*t*x**(m-2) + m*x**(m-1)) > m*0.998
        roots.append(x)
    for k in (1, 2, 3):
        assert abs(sum(x**(-k) for x in roots) - t**k) < 1e-13
    return roots


def check_roots():
    grid = [-0.001, -0.0003, 0, 0.0007, 0.001]
    for t, v in product(grid, repeat=2):
        roots = spectrum(16, t) + spectrum(24, v)
        assert min(abs(x-y) for i, x in enumerate(roots) for y in roots[:i]) > 0.02
    # The tempting pair (8,24) has shared roots at zero trace.
    assert abs(exp(1j*pi/8)**24 + 1) < 1e-13
    print(len(grid)**2, "local spectra with simple disjoint roots")


def check_displacements(real):
    assert len(real) == 12
    # Exercise both signs and all choices in this finite subfamily.
    # The test scale is for the identities alone. No numerical c is claimed.
    a = [0.01 / len(b)**4 for b in real]
    primes = [2, 3, 5, 7, 11, 13, 31, 101]
    for j, bits in enumerate(product((0, 1), repeat=len(real))):
        p = primes[j % len(primes)]
        vals = [x*bit for x, bit in zip(a, bits)]
        trace = []
        for sign in (-1, 1):
            u = -sum(value(b, p)*expm1(sign*x*ln(p)) for b, x in zip(real, vals))/sqrt(p)
            assert abs(u.imag) < 1e-16
            assert abs(u) <= sum(vals) * ln(p) * p**(-1/3)
            trace.append(u)
        # Independent evaluation of the sum via 2-2 cosh(y) = -4 sinh(y/2)^2.
        even = -4*sum(value(b, p)*sinh(x*ln(p)/2)**2 for b, x in zip(real, vals))/sqrt(p)
        assert abs(sum(trace) - even) <= 2e-15 * sum(vals)
    # Test the orientation of the pole integrals independently by quadrature.
    for x, z in product(a, [0.21-0.03j, 0.27+1.8j, 0.3]):
        steps = []
        for d in [x, -x]:
            n = 128
            integral = -d/(3*n) * sum(
                (1 if k in [0, n] else 4 if k % 2 else 2) / (z-d*k/n)
                for k in range(n+1))
            assert abs(integral - (log(z-d) - log(z))) < 2e-15
            steps.append(exp(integral))
        assert abs(steps[0]*steps[1] - (1-(x/z)**2)) < 2e-15
        assert abs(steps[0]**2 - (1-(x/z)**2)) > 1e-10
    print(2**len(real), "subsets and", 6*len(real), "signed pole integrals")



def test_log_remainders():
    """Compare the logarithm, the direct quotient and the spectral product."""
    worst = 0
    n = 0
    for m, p in product([16, 24], [2, 3, 17, 257, 104729]):
        cap = ln(p) / p**(1/3)
        for t in [min(cap, 1e-3)*c for c in [-1, -0.5, 0, 0.75, 1]]:
            roots = spectrum(m, t)
            for k in range(48):
                w = p**(-7/24)*exp(1j*tau*k/48)
                d = w**m - t*(w+w**(m-1))
                assert abs(d) < 0.5
                e = -log(1+d)-t*w
                f = 1+0j
                for r in roots:
                    f *= (1 - w/r)
                assert abs(exp(e+t*w)*f-1) < 4e-14
                # Derivative with respect to the normalized prime trace.
                slope = cap*((w+w**(m-1))/(1+d)-w)
                worst = max(worst,p**(7/6)*max(abs(e),abs(slope)))
                n += 1
    assert worst < 1
    print(n, "local logarithms and derivatives, scaled maximum", round(worst, 6))


def test_reflection(real):
    """Exact finite divisor model. Any nonvanishing multiplier preserves it."""
    displacements = [F(1, 101 * len(a)**4) for a in real]
    # The trivial twist is inactive. Include all subsets of the others.
    bad = 0
    for S in product((0, 1), repeat=len(real)-1):
        for d, active in zip(displacements, (0,) + S):
            z = active*d
            left = lambda x: x-z
            right = lambda x: x+z
            assert (left(z) == left(-z) == 0) == (not active)
            assert (right(z) == right(-z) == 0) == (not active)
            assert left(z)*right(z) == left(-z)*right(-z) == 0
            # Assign the same direction to both factors as a negative control.
            if active:
                assert left(z)**2 != left(-z)**2
                bad += 1
    assert bad == (len(real)-1)*2**(len(real)-2)
    print(bad, "unpaired divisors detected in the wrong-sign control")


def test_extraction():
    """An independent B-spline formula tests the compact frequency window."""
    # Integral of (it)^m sinc(t)^k exp(i t x) dt / (2 pi), at integer x.
    def value(k, m, x):
        r = k-1-m
        num = sum((-1)**l*comb(k, l)*max(x+k-2*l, 0)**r for l in range(k+1))
        return F(num, 2**k * factorial(r))

    for m in (0, 2, 4):
        k = 14
        assert (-1)**(m//2)*value(k, m, 0) > 0
        assert value(k, m+1, 0) == 0  # odd pole order fails
        for x in (0, k//2, k, k+1, -2*k):
            dt = 0.025
            v = (1 if m == 0 else 0) + 2*sum(
                (-1)**(m//2)*t**m*(sin(t)/t)**k*cos(t*x)
                for t in (dt*j for j in range(1, 4001)))
            assert abs(v*dt/tau - float(value(k, m, x))) < 1e-13
        assert all(value(k, m, x) == 0 for x in range(k, 5*k+1))
    for n in range(1, 10001):
        assert 4*n*ln((n+1)/n) > 1
    assert 0.5*ln(2) < 1 and value(14, 0, 5) != 0
    print("Coefficient extraction windows checked for pole orders 0, 2 and 4")


if __name__ == "__main__":
    check_roots()
    family = check_characters()
    check_displacements(family)
    test_reflection(family)
    test_log_remainders()
    test_extraction()
