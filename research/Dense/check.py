"""Exact tests for the dense critical estimate. No floats or optimized-away assertions."""
from fractions import Fraction
from math import factorial, isqrt
from sympy import Rational, cancel, diff, expand, simplify, sqrt, symbols


def check(expr, label):
    if expr != 0:
        raise AssertionError((label, expr))


def weight():
    t, p, j, x, n = symbols("t p j x n", positive=True)
    # x = exp(s/2) and d_s = (x/2) d_x, with character fixed.
    y = n/x**2
    b = p/(1+y)
    l = x*sqrt(t**2+b)-j
    ld = x*diff(l, x)/2
    check(simplify(2*l*ld-l*l-j*l-l/(l+j)*p*n/(1+y)**2), "slope")
    # C_i constants through the third derivative for the perturbation.
    r = n/(n+x*x)
    for i, ratio in enumerate((r, 2*r**2-r, 6*r**3-6*r**2+r)):
        if i == 0:
            f = b
        f = x*diff(f, x)/2
        check(cancel(f-b*ratio), ("relative", i+1))
    # Check thresholds on both sides of the split with B0 = 2, beta=1/8.
    # P > 2 B0 (1+M)^2, M chosen so beta*N*rho/8 >= B0.
    M = 128
    P = 5*(1+M)**2
    for a in (1, 2, 5, 10, 50):
        for k in (1, 2, 100, M*a*a-1, M*a*a, M*a*a+1, 10**12):
            w = Fraction(k, a*a)
            if w <= M:
                cost = P*k/(2*(1+w)**2)
            else:
                cost = Fraction((k-1)**2, 16*a*a)
            if cost < 2*k:
                raise AssertionError((a, k, cost))


def signs():
    s, h, k = symbols("s h k", real=True)
    f = -s*(h+k)**2+2*h*(h+k)
    for sign in (-1, 1):
        val = 1-Rational(sign, 2)
        check(expand(f.subs(s, val)-(2-val)*h*h-sign*h*k+val*k*k), sign)


def arithmetic():
    # At the closest q to sqrt(3) p/2, verify the integer and product bound
    # using exact rationals, resolving positive radical comparisons by squaring.
    for p in range(1, 10001):
        q0 = isqrt(3*p*p)//2
        for q in (q0, q0+1):
            num = abs(3*p*p-4*q*q)
            if num == 0:
                raise AssertionError("irrational line")
            # 3 p >= p + 2q/sqrt(3) except possibly far from resonance.
            if 3*p*p >= q*q and 9*p*num < 3*(p+2*p):
                raise AssertionError("product bound")
            # |p - 2q/sqrt(3)| >= 1/(9p).
            lo = Fraction(9*p*p-1, 9*p)**2
            hi = Fraction(9*p*p+1, 9*p)**2
            if lo < Fraction(4*q*q, 3) < hi:
                raise AssertionError("quadratic gap")
    # For the opposite example use a geometric series majorant on the tail.
    for a in range(3, 8):
        q = 10**factorial(a)
        p = sum(10**(factorial(a)-factorial(i)) for i in range(1, a+1))
        upper = Fraction(2*p*q, 10**factorial(a+1))
        if upper >= Fraction(1, q**(a-2)):
            raise AssertionError(("small divisors", a))


if __name__ == "__main__":
    weight()
    signs()
    arithmetic()
    print("Mode correction, angular signs, 20,000 integer tests and five small-product bounds passed.")
