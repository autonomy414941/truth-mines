"""Exact algebra and counterexample checks for critical-ends.md.

Requires SymPy.  The tests do not certify elliptic estimates, nonlinear
existence, the Baire reduction, or a statement about generic late evolution.
"""
from itertools import product
from functools import lru_cache
import random

import sympy as s


I = range(3)
X = x, y, z = s.symbols("x y z", real=True)
triples = tuple(product(I, repeat=3))
pairs = tuple(product(I, repeat=2))
delta = lambda i, j: int(i == j)


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def zero(expr, label):
    require(s.expand(expr) == 0, label)


def tilt_flux():
    h = {(i, j): s.Function("h%d%d" % (min(i, j), max(i, j)))(*X)
         for i, j in pairs}
    gamma = {(a, i, j): (h[j, a].diff(X[i]) + h[i, a].diff(X[j])
                           - h[i, j].diff(X[a])) / 2 for a, i, j in triples}
    ric = {(i, j): sum(gamma[a, i, j].diff(X[a])
                         - gamma[a, a, i].diff(X[j]) for a in I) for i, j in pairs}
    scal = sum(ric[a, a] for a in I)
    for i in I:
        zero(sum(ric[i, a].diff(X[a]) for a in I)-scal.diff(X[i])/2,
             "linear contracted Bianchi")
    for j, f in enumerate(X):
        p = {(i, a): gamma[j, i, a]+f*ric[i, a] for i, a in pairs}
        for i in I:
            zero(sum(gamma[j, i, a].diff(X[a]) - gamma[j, a, a].diff(X[i])
                     for a in I) + ric[i, j], "contracted Gamma sign")
            zero(sum(p[i, a].diff(X[a])-p[a, a].diff(X[i]) for a in I)
                 + (f*scal).diff(X[i])/2 + delta(i, j)*scal/2, "tilt divergence")
            zero(sum((-2*f*h[i, a]).diff(X[a])-(-2*f*h[a, a]).diff(X[i])
                     + 2*f*(h[i, a].diff(X[a])-h[a, a].diff(X[i])) for a in I)
                 + 2*(h[i, j]-delta(i, j)*sum(h[a, a] for a in I)), "tilt energy")
    E = s.Symbol("E")
    P = s.Matrix(s.symbols("P1:4"))
    J = s.Matrix([[E]]).row_join(-P.T).col_join(P.row_join(-E*s.eye(3)))
    zero(J.det()+E**2*(E**2-P.dot(P)), "four-parameter determinant")
    require(J.subs(dict(zip((E, *P), (1, 0, 0, 1)))).rank() == 3,
            "null obstruction was lost")
    print("PASS  all linear tilt identities on arbitrary metric jets, timelike determinant and null failure")


def tt_symbol():
    xi = s.Matrix(X)
    e = s.Matrix([1, 0, 0])
    r2 = xi.dot(xi)
    u = r2*e-x*xi
    v = xi.cross(e)
    sym = u*u.T-r2*v*v.T
    for row in sym*xi:
        zero(row, "TT contraction")
    zero(s.trace(sym), "TT trace")
    for axis in I:
        r = s.eye(3)
        r[axis, axis] = -1
        for elem in sym.subs(X[axis], -X[axis])-r*sym*r.T:
            zero(elem, "reflection of TT symbol")
    return sym


# Integrals divided by 4*pi on the unit ball. All polynomials below
# have integer or rational coefficients. No quadrature is used.
@lru_cache(maxsize=None)
def moment(exponents):
    if any(a % 2 for a in exponents):
        return s.Integer(0)
    return s.prod(s.factorial2(a-1) for a in exponents) / s.factorial2(sum(exponents)+3)


Poly = lambda f: s.Poly(f, *X, domain=s.QQ)
ONE = Poly(1)
ZERO = Poly(0)
XX = tuple(map(Poly, X))


def integral(poly):
    return sum((coef*moment(idx) for idx, coef in poly.terms()), s.Integer(0))


def exact_packet():
    symbol = tt_symbol()
    # A finite-regularity check of the identities. The proof uses a C-infinity
    # bump. This polynomial and all boundary jets needed below vanish.
    psi = (ONE-sum(t*t for t in XX))**7

    def op(entry):
        ans = ZERO
        for idx, coef in Poly(entry).terms():
            term = psi
            for i, order in enumerate(idx):
                for _ in range(order):
                    term = term.diff(X[i])
            ans += term.mul_ground(coef)
        return ans

    h = {(i, j): op(symbol[i, j]) for i, j in pairs}
    require(sum(h[i, i] for i in I).is_zero, "compact TT trace")
    d = {(i, j, k): h[j, k].diff(X[i]) for i, j, k in triples}
    require(all(sum(d[i, i, j] for i in I).is_zero for j in I), "compact TT divergence")
    gram = s.Matrix(3, 3, lambda i, j: integral(
        sum(d[i, a, b]*d[j, a, b] for a, b in pairs)))
    require(gram.is_diagonal() and all(gram[i, i] > 0 for i in I), "derivative Gram")
    gamma = {(a, i, j): (d[i, j, a]+d[j, i, a]-d[a, i, j]).mul_ground(s.Rational(1, 2))
             for a, i, j in triples}
    gamma2 = {(a, i, j): -sum(h[a, b]*gamma[b, i, j] for b in I) for a, i, j in triples}
    # Scalar coefficient computed directly via the two Christoffel orders.
    scalar = sum(gamma2[a, i, i].diff(X[a])-gamma2[a, a, i].diff(X[i]) for i, a in pairs)
    scalar += sum(gamma[a, a, b]*gamma[b, i, i]-gamma[a, i, b]*gamma[b, a, i]
                  for a, i, b in triples)
    scalar -= sum(h[i, j]*(gamma[a, i, j].diff(X[a])-gamma[a, a, i].diff(X[j]))
                  for a, i, j in triples)
    require(integral(scalar) == -s.trace(gram)/4, "negative metric quadratic mass")
    for direction in I:
        p = {(i, j): d[direction, i, j] for i, j in pairs}
        hp = sum(h[i, j]*p[i, j] for i, j in pairs)
        m = []
        for i in I:
            m.append(hp.diff(X[i]) - sum(
                h[a, b]*p[i, b].diff(X[a]) + gamma[b, a, i]*p[b, a] + gamma[b, a, a]*p[i, b]
                for a, b in pairs))
        total_p = s.Matrix([integral(entry) for entry in m])
        require(total_p == -gram[:, direction]/2, "TT mixed momentum")
        scalar_full = scalar - sum(p[i, j]*p[i, j] for i, j in pairs)
        require(integral(scalar_full) == -s.trace(gram)/4-gram[direction, direction], "TT energy")
        for j in I:
            require(integral(XX[j]*scalar_full) == 0, "intrinsic boost")
            require(all(integral(XX[j]*entry) == 0 for entry in m), "intrinsic rotation")
        for axis in I:
            if axis == direction:
                continue
            v = s.eye(3)[:, axis]*s.Rational(3, 2)
            dvec = s.eye(3)[:, direction]
            # Momentum of the reflected pair is the negative of the first.
            J = v.cross(total_p)+(-v).cross(-total_p)
            require(J == -gram[direction, direction]*v.cross(dvec), "reflected pair")
            require(J != s.zeros(3, 1), "rotation vanished")
            require(v.cross(total_p)+(-v).cross(total_p) == s.zeros(3, 1),
                    "deliberately reversed reflection did not cancel")
            require(v*integral(scalar_full)+(-v)*integral(scalar_full) == s.zeros(3, 1),
                    "boost cancellation")
        pure = -sum(p[i, j]*p[i, j] for i, j in pairs)
        require(integral(pure) == -gram[direction, direction], "pure k boost normalization")
    print("PASS  explicit TT packet, exact quadratic Hamiltonian and momentum integrals, six rotation axes")
    print("      derivative Gram divided by 4*pi =", tuple(gram.diagonal()))


def cancellation():
    rng = random.Random(7351)
    for j in range(64):
        M = s.Matrix(6, 7, [rng.randint(-500, 500) for _ in range(42)])
        if j == 0:
            M = s.zeros(6, 7)
        elif j % 4 == 0:
            M[5, :] = 3*M[0, :]+M[1, :]
        elif j % 3 == 0:
            M[2, :] *= 10**35
        N = M.nullspace()
        require(bool(N), "six tests killed seven templates")
        z = N[0]
        require(z.dot(z) > 0 and M*z == s.zeros(6, 1), "invalid coefficient kernel")
        require(sum(t*t/z.dot(z) for t in z) == 1, "quadratic magnitude changed")
    require(not s.eye(6).nullspace(), "six templates cannot always suffice")
    # Fix unit angular size, then drive the charge-integral translation cost
    # to zero. In the inverse order of limits a single shell cannot balance log L.
    for j in range(2, 22):
        n = j**4
        alpha = s.Rational(1, j)
        L = s.Integer(2)**j
        require(n*alpha**2 > j, "distributed angular capacity")
        require(alpha**2 < j, "single shell test")
        require(sum((alpha**2/(L*2**i) for i in range(12)), s.Integer(0)) < 2*alpha**2/L,
                "translation series")
        require(alpha*n > alpha**2*n, "mixed terms can dominate without cancellation")
    print("PASS  64 exact cancellation systems, deficient ranks, six-template failure and scale separation")


def minkowski_graph():
    r, eps = s.symbols("R epsilon", positive=True)
    # f = epsilon log(1+r^2)/2, induced metric radial factor and
    # Cartesian radial/tangential Hessian eigenvalues at r e1.
    fp = eps*r/(1+r**2)
    q = 1-fp**2
    kr, kt = -fp.diff(r)/s.sqrt(q), -fp/(r*s.sqrt(q))
    # R_g = 2(1-1/q)/r^2 + 2 q'/(r q^2) in area radius.
    R = 2*(1-1/q)/r**2 + 2*q.diff(r)/(r*q**2)
    require(s.simplify(R+(kr/q+2*kt)**2-((kr/q)**2+2*kt**2)) == 0, "Hamiltonian")
    require(s.simplify((kr/q-kt)/r-kt.diff(r)) == 0, "momentum")
    require(s.limit(r**2*kr, r, s.oo) == eps, "radial tail")
    require(s.limit(r**2*kt, r, s.oo) == -eps, "angular tail")
    require(s.limit(r*(1-q), r, s.oo) == 0, "metric tail")
    print("PASS  exact Minkowski graph constraints and nonzero critical second-form tail")


def main():
    tilt_flux()
    exact_packet()
    cancellation()
    minkowski_graph()
    print("All algebraic checks passed. No nonlinear evolution or genericity was tested by computation.")


if __name__ == "__main__":
    main()
