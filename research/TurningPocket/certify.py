"""Exact sign checks on a trapped PS pocket and on the orbit derivative."""
from itertools import product
from math import comb

from sympy import Poly, Rational as R, cancel, diff, fraction, symbols

x, y, a = symbols("x y a")
nu, lam = R(1, 9), R(667, 1000)
d = 1-nu
a0 = R(16321, 10000)
ix = (R(-39, 100), R(-29, 100))
iy = (R(-231, 100), R(-211, 100))
ia = (a0-R(1, 100000), a0+R(1, 100000))
center = {x: R(-34, 100), y: R(-221, 100)}


def require(b, name):
    if not b:
        raise AssertionError(name)


def H(x, y):
    return (1+lam**2-nu**2+2*lam*nu*(1-x**2)*y
            +2*lam*x*(1-nu**2*y**2)+x**2*y**2*nu*(1-lam**2-nu**2))


def D(z):
    return 1+lam*z+nu*z*z


def G(z):
    return (1-z*z)*D(z)


def A(z):
    return (1-z*z)*((d*d-lam*lam)*(1+nu)+z*lam*(1+2*nu-3*nu*nu-lam*lam))


def B(z):
    return (2*lam**2+z*lam*(d*d+lam**2)+z**2*(d*d-lam**2)*(1+nu)
            +z**3*lam*(1-3*nu**2+2*nu**3-lam**2)-z**4*d*nu*(lam**2+nu**2-1))


def C(z):
    return lam*((lam**2+nu**2-1)*z+2*lam)


qx = cancel(B(x)/G(x)-2*a*C(x)/(3*D(x))-A(x)/G(x)*a*a)
qy = cancel(A(y)/G(y)+2*a*C(y)/(3*D(y))-B(y)/G(y)*a*a)
q = qx+qy


def certify(poly, box, name, sub=1):
    """Positive polynomial on a closed box by tensor Bernstein coefficients."""
    vars0 = tuple(box)
    test = Poly(poly, *vars0)
    degrees = test.degree_list()
    count = 0
    for patch in product(*(range(sub) for _ in vars0)):
        shifted = test
        for var, index in zip(vars0, patch):
            l, h = box[var]
            shifted = Poly(shifted.as_expr().subs(var, l+(h-l)*(index+var)/sub), *vars0)
        terms = shifted.terms()
        for j in product(*(range(n+1) for n in degrees)):
            val = 0
            for i, term in terms:
                w = 1
                for k, s, n in zip(i, j, degrees):
                    w *= R(comb(s, k), comb(n, k))
                val += term*w
            require(val > 0, (name, patch, j, val))
            count += 1
    return count


def positive(expr, box, name, sub=1):
    n, e = fraction(cancel(expr))
    left = e.subs({var: pair[0] for var, pair in box.items()})
    s = 1 if left > 0 else -1
    total = certify(s*e, box, name+" den", sub)+certify(s*n, box, name, sub)
    print(name, total)


def run():
    require(D(iy[0]) > 0 and diff(D(y), y).subs(y, iy[0]) > 0, "horizon")
    b = {x: ix, y: iy}
    positive(H(x, y), b, "metric")
    positive(-H(y, x), b, "ergoregion")
    lo = R(16319, 10000)
    wide = (lo, ia[1])
    first = q.subs({**center, a: lo})
    estimate = first-sum(diff(q, t).subs({**center, a: lo})**2 for t in (x, y))
    require(estimate > 0, "bottom")
    print("lower clearance", estimate)
    positive(diff(qx, x, 2)-1, {x: ix, a: wide}, "xx")
    positive(diff(qy, y, 2)-R(1, 2), {y: iy, a: wide}, "yy")
    positive(-diff(q, a)-3, {**b, a: wide}, "slope")
    positive(-q.subs(center)-R(1, 4000), {a: ia}, "inner")
    for h in ix:
        positive(q.subs(x, h)-R(1, 1000), {y: iy, a: wide}, "x edge", 4)
    for h in iy:
        positive(q.subs(y, h)-R(1, 1000), {x: ix, a: wide}, "y edge", 4)
    X = -H(y, x)/H(x, y)
    Y = (x-y)**2*d**2/H(x, y)*(G(x)*diff(X, x)**2-G(y)*diff(X, y)**2)
    J = (diff(X, x)*diff(Y, y)-diff(X, y)*diff(Y, x)).subs({x: 0, y: -2})
    require(J != 0, "stationary invariants")
    print("invariant Jacobian", J)


if __name__ == "__main__":
    run()
