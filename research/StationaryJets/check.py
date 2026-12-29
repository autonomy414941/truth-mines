"""Algebraic and obstruction checks for the high-derivative argument."""
from itertools import product
from math import comb, factorial
from random import Random
from fractions import Fraction
from sympy import Matrix, Rational, diag, expand, eye, symbols, zeros, cancel

rng = Random(217359)


def check(x, label):
    if x != 0:
        raise AssertionError((label, x))


def stress(dim, rank):
    # In a normal frame; keep arbitrary bundle-valued jets, including
    # a nonzero antisymmetric part in the second covariant derivative.
    ids = range(dim)
    eps = [-1]+[1]*(dim-1)

    def vec():
        return Matrix([rng.randint(-5, 5) for _ in range(rank)])

    def mat():
        A = Matrix.hstack(*(vec() for _ in range(rank)))
        return A+A.T

    B, dB = mat(), [mat() for _ in ids]
    u = [vec() for _ in ids]
    v = [[vec() for _ in ids] for _ in ids]

    def bi(A, x, y):
        return x.dot(A*y)

    def deriv(a, b, c):
        return (bi(dB[a], u[b], u[c])+bi(B, v[a][b], u[c])
                +bi(B, u[b], v[a][c]))

    wave = sum((eps[a]*v[a][a] for a in ids), zeros(rank, 1))
    for b in ids:
        lhs = sum(eps[a]*(deriv(a, a, b)-Rational(1, 2)*deriv(b, a, a))
                  for a in ids)
        rhs = bi(B, wave, u[b])+sum(eps[a]*(
            bi(B, u[a], v[a][b]-v[b][a])+bi(dB[a], u[a], u[b])
            -Rational(1, 2)*bi(dB[b], u[a], u[a])) for a in ids)
        check(lhs-rhs, "stress")


def simplex():
    # Normalized Dirichlet(1,...,1) integral.
    def moment(a):
        val = Fraction(factorial(len(a)-1), factorial(sum(a)+len(a)-1))
        for i in a:
            val *= factorial(i)
        return val

    for m in range(2, 6):
        for a in product(range(4), repeat=m):
            for j in range(m):
                derivative = -sum(a)*moment(a)
                if a[j]:
                    derivative += a[j]*moment(a[:j]+(a[j]-1,)+a[j+1:])
                flux = 0 if a[j] else (m-1)*moment(a[:j]+a[j+1:])
                check(derivative-(m-1)*moment(a)+flux, "simplex")


def weights():
    # Worst shift among Sobolev orders, low/high split in Bounds.
    for k in range(12, 160):
        for n in (k-1, k-2):
            for i in range(n//2+1):
                if max(i-1, 0)+max(n-i-4, 0) > n-4:
                    raise AssertionError(("A shift", k, n, i))
                check(comb(n, i)*factorial(i)*factorial(n-i)-factorial(n),
                      "factorial")
                if i+3 >= k or 2*(n-i+1) < n+1:
                    raise AssertionError("index")


def geometry():
    z, m, r, k, l = symbols("z m r k l", nonzero=True)
    n = r*r+k*k+l*l
    symbol = n/z**4-z*z*m*m
    escape = -symbol.diff(z)/2
    check(cancel(escape-3*z*m*m-2*symbol/z), "normal momentum")
    # A pure real trace-free tensor can have a positive contracted square
    # with no fully symmetric exchangeable fourth moment.
    L, W = diag(-1, 1, 1), diag(0, 1, -1)
    check((L*W).trace(), "trace")
    check(W[1, 1]*W[2, 2]-W[1, 2]*W[2, 1]+1, "exchange obstruction")
    # Two branches touch, their derivatives have opposite signs.
    t = symbols("t")
    A = eye(2)+diag(t, -t)
    B = eye(2)-diag(t, -t)
    p = Matrix([1, 0])
    check(expand(p.dot((A+B)*p)-2), "tie")


if __name__ == "__main__":
    for n in range(3, 7):
        for r in (2, 5, 11):
            stress(n, r)
    simplex()
    weights()
    geometry()
    print("Stress divergence, simplex fluxes, weights, Kasner derivative, exchange and tie checks passed.")
