"""Exact local checks for logarithmic continuation. No numerical tolerances."""
from math import factorial
from itertools import product
from sympy import (Function, Matrix, Rational as R, Symbol, cancel, diff, exp, expand,
                   log, symbols)


def check(expression, name):
    if cancel(expression) != 0:
        raise AssertionError((name, expression))


def plane_wave():
    # The signs use R^i_jkl V^j = ([nabla_k,nabla_l] V)^i.
    u, v, x, y, z = coordinates = symbols("u v x y z")
    a = Function("a")(u)
    g = Matrix([[a*(x**2-y**2), 1, 0, 0, 0],
                [1, 0, 0, 0, 0], [0, 0, 1, 0, 0],
                [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]])
    inv = g.inv()
    indices = range(5)
    check(inv[0, 0], "null normal")
    check(g.det()+1, "Lorentz volume")
    gamma = {}
    for i, j, k in product(indices, repeat=3):
        gamma[i, j, k] = expand(sum(inv[i, m]*(
            diff(g[m, j], coordinates[k])+diff(g[m, k], coordinates[j])
            -diff(g[j, k], coordinates[m]))/2 for m in indices))

    def curvature(i, j, k, l):
        return expand(diff(gamma[i, l, j], coordinates[k])
                      -diff(gamma[i, k, j], coordinates[l])
                      +sum(gamma[i, k, m]*gamma[m, l, j]
                          -gamma[i, l, m]*gamma[m, k, j] for m in indices))

    for j, l in product(indices, repeat=2):
        check(sum(curvature(i, j, i, l) for i in indices), f"Ric_{j}{l}")
    for j, k in product(range(2, 5), repeat=2):
        check(curvature(j, 0, k, 0)+diff(g[0, 0], coordinates[j],
                                             coordinates[k])/2,
              f"tidal_{j}{k}")


def moments():
    # Finite weighted atoms with independent locations and positive masses.
    t = Symbol("t", positive=True)
    x, y, z, a, b, c = symbols("x y z a b c", positive=True)
    for sign in (-1, 1):
        masses = [(p, m*exp(2*sign*t*p)) for p, m in [(x,a), (y,b), (z,c)]]
        total = sum(v for p, v in masses)
        mean = sum(p*v for p, v in masses)/total
        variance = sum(v*p**2 for p, v in masses)/total - mean**2
        cost = sign*log(total)/2
        G = sign*(t*diff(cost, t)-cost)
        check(diff(cost, t) - mean, "first moment")
        check(diff(G, t) - 2*t*variance, "cost derivative")
        check(diff(sign*cost/t, t) - G/t**2, "comparison")
        # Do this last identity at the level of moments to avoid log expansion.
        m, h, s = symbols("m h s")
        check(t**2*(m**2+s)-2*t*m*h+h**2 - ((t*m-h)**2+t**2*s),
              "residual cost")


def localization():
    # Order-j chain rule for a quadratic phase, including odd j.
    x, t, u = symbols("x t u")
    f = Function("f")
    arg = t*x+u*x*x/2
    D = f(arg)
    for j in range(13):
        formula = sum(factorial(j) // (factorial(j-2*i)*factorial(i)*2**i)
                      * t**(j-2*i)*u**i * diff(f(x), x, j-i).subs(x, 0)
                      for i in range(j//2+1))
        check(D.subs(x, 0).doit()-formula.doit(), "chain rule "+str(j))
        D = expand(diff(D, x))


def cylinder():
    t, d, y, z, a, p = symbols("t d y z a p", real=True)
    H = y-z
    E = d*d+H*H+a*a
    cross = 4*t*H*y
    multiplier = t*((d+y)**2-y**2+a*a-t**2*p*p)
    q = (d+y)**2+3*y*y-4*z*y+a*a-t**2*p*p
    check(cross+multiplier-t*q, "cylinder multiplier")
    check(q-(R(1,4)*E-3*z*z-t*t*p*p) - (
        R(1,2)*(d+y)**2+R(1,4)*(d+2*y)**2+R(3,4)*a*a
        + R(1,4)*(y+z)**2+2*(z-y)**2+R(1,2)*z*z), "angular loss")


if __name__ == "__main__":
    plane_wave()
    moments()
    localization()
    cylinder()
    print("Passed plane wave, both variance signs, quadratic chain and angular loss tests.")
