"""Finite exact checks for the transverse estimate. No asymptotic tests."""
from itertools import product
from random import Random

from sympy import Matrix, Rational, expand, eye, factorial, symbols, zeros
from sympy.functions.combinatorial.numbers import stirling

rng = Random(712610)
half = Rational(1, 2)


def zero(x, label):
    if isinstance(x, Matrix):
        for i, val in enumerate(x):
            zero(val, (label, i))
    elif expand(x) != 0:
        raise AssertionError((label, x))


def block(n):
    a = Matrix(n, n, lambda i, j: rng.randint(-4, 4))
    return a + a.T


def tidal():
    """Work directly in (u,rho,x) coordinates, with nonconstant Gamma."""
    ids = range(5)
    scale = Rational(rng.randint(1, 7), rng.randint(1, 7))
    base = block(3)
    g = block(5)
    g[2:, 2:] = eye(3) + base.T*base
    # g[u,rho] = Gamma(x), g[rho,rho] = g[rho,i] = 0.
    # Off the horizon the u,u and u,i jets are arbitrary.
    g[:, 1] = zeros(5, 1)
    g[1, :] = zeros(1, 5)
    g[0, 1] = g[1, 0] = scale
    dg = [block(5) for _ in ids]
    ddg = {}
    for j in ids:
        dg[j][1, 1:] = zeros(1, 4)
        dg[j][1:, 1] = zeros(4, 1)
        if j < 2:
            dg[j][0, 1] = dg[j][1, 0] = 0
        for k in range(j + 1):
            a = block(5)
            a[1, 1:] = zeros(1, 4)
            a[1:, 1] = zeros(4, 1)
            if k < 2:
                a[0, 1] = a[1, 0] = 0
            ddg[j, k] = ddg[k, j] = a
    inverse = g.inv()
    lower = {(i, j): half*Matrix([
        dg[i][j, k] + dg[j][i, k] - dg[k][i, j] for k in ids
    ]) for i, j in product(ids, repeat=2)}
    upper = {ij: inverse*v for ij, v in lower.items()}
    zero(upper[1, 1], "affine")

    def curvature(i, j, k, t):
        return (half*(ddg[j, k][i, t]+ddg[i, t][j, k]
                      -ddg[i, k][j, t]-ddg[j, t][i, k])
                +lower[i, t].dot(upper[j, k])-lower[i, k].dot(upper[j, t]))

    actual = Matrix(3, 3, lambda i, j: curvature(1, i+2, 1, j+2))
    first = dg[1][2:, 2:]
    predicted = -half*ddg[1, 1][2:, 2:] + first*g[2:, 2:].inv()*first/4
    zero(actual-predicted, "tidal")
    return g[2:, 2:], first


def variation():
    p, u = tidal()
    q, v = tidal()
    b, db = p-q, u-v
    c, d = p.inv(), q.inv()
    zero(u*c*u-v*d*v-(db*c*u-v*d*b*c*u+v*d*db), "low derivative error")


def calculus():
    z, h, d, t, a = symbols("z h d t a")
    zero(-(z+h)**2+2*(z+h)*h-h**2+z**2, "angular commutator")
    zero((d+z+h)**2-(z+h)**2-d**2-2*d*(z+h), "energy")
    # b = exp(s/2) y and d denotes the formal derivative of y.
    zero((d+half)**2 + (d+half) - d**2 - 2*d - 3*half**2,
         "Euler second derivative")
    # Test D^i as a polynomial in radial jets, using falling factorials.
    for i in range(1, 23):
        falling = 1
        total = 0
        for j in range(1, i+1):
            falling *= (t-j+1)
            factor = stirling(i, j, kind=2)
            if factorial(j)*factor > j**i:
                raise AssertionError(("surjections", i, j))
            total += falling*factor
        zero(total - t**i, ("Euler power", i))
    # Positive angular term is independent of the magnitude of Z.
    zero(-(z+h)**2+2*(z+h)*h + a - (a-z**2+h**2), "no twist sign")


def tilt():
    s = Matrix([1, 3, 4, 8])
    x = symbols("x", positive=True)
    mass = Matrix([x**(2*i)*j for i, j in zip(s, [3, 12, 7, 5])])
    total = sum(mass)
    first = s.dot(mass)
    second = Matrix([i*i for i in s]).dot(mass)
    zero(x*total.diff(x)-2*first, "mean")
    zero(x*(first.diff(x)*total-first*total.diff(x))
         -2*(second*total-first**2), "variance")


if __name__ == "__main__":
    for _ in range(15):
        variation()
    calculus()
    tilt()
    print("30 tidal two-jets, inverse differences, commutator, Euler powers and tilt passed")
