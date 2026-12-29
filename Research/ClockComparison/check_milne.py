"""Checks of the two flat blocks and the one-ended gluing input in milne.tex."""
from itertools import product
from math import acosh, exp, log2
import sympy as s

I = s.eye(3)


def af_input():
    x = s.Matrix([1, 1, 0])
    v = s.sqrt(2)
    psi = s.S(1)
    grad = s.zeros(3, 1)
    h = s.zeros(3)
    for y, w in [(0*x, 1)] + [(a*I.col(i), v) for i, a in product(range(3), (1, -1))]:
        d = x-y
        r = s.sqrt(d.dot(d))
        psi += w/r
        grad -= w*d/r**3
        h += w*(3*d*d.T/r**5 - I/r**3)
    assert h.trace().expand() == 0
    R = -2*psi*h + 6*grad*grad.T - 2*grad.dot(grad)*I
    assert R.trace().expand() == 0
    predicted = [
        3*v/2+2*s.sqrt(6)/9+17*s.sqrt(10)/125,
        3*v/4-2*s.sqrt(6)/9-7*s.sqrt(10)/125,
        -9*v/4-2*s.sqrt(10)/25]
    assert [e.expand().coeff(s.sqrt(6)) for e in predicted] == [
        s.Rational(2, 9), -s.Rational(2, 9), 0]
    # Exact sign automorphism in the basis 1,sqrt(2),sqrt(3),...,sqrt(30).
    def flip(expr):
        expr = expr.expand()
        return expr.xreplace({s.sqrt(d): -s.sqrt(d) for d in [2, 6, 10, 30]})
    for vec, l in zip([x, s.Matrix([1,-1,0]), I.col(2)], predicted, strict=True):
        assert (h*vec-l*vec).expand().is_zero_matrix
        e = ((vec.T*R*vec)[0]/vec.dot(vec)).expand()
        assert (R*vec-e*vec).expand().is_zero_matrix
        assert (e-flip(e)+4*l).expand() == 0
        print("Hessian, scaled Ricci", l, e.evalf(12))
    # Stereographic weights, including north and south.
    X = s.Matrix(s.symbols("x y z", real=True))
    L = X.dot(X)+1
    Y = s.Matrix([L-2, *(2*X)])/L
    for i, j in product(range(4), [-1, 1]):
        P = s.eye(4).col(i)*j
        r2 = (Y-P).dot(Y-P)
        w2 = 1 if i == 0 and j > 0 else (
            1/X.dot(X) if i == 0 else 2/(X-I.col(i-1)*j).dot(X-I.col(i-1)*j))
        assert s.cancel(4/L/r2-w2) == 0
    print("All eight conformal poles and the static obstruction checked exactly")


def affine_holonomy():
    # Equivariance of affine Minkowski Killing fields. The two sample
    # boosts are algebraic tests for distinct axes, not a presentation
    # of a surface group.
    E = s.eye(4)
    eta = s.diag(-1, 1, 1, 1)
    pairs = [(i, j) for i in range(4) for j in range(i)]
    fields = s.symbols("k0:10")
    U = s.zeros(4)
    for t, (i, j) in zip(fields[:6], pairs, strict=True):
        U[i, j] = t
        U[j, i] = -t
    L, w = eta*U, s.Matrix(fields[6:])
    zero = 0*w
    def boost(j):
        A = E.copy()
        A[0, 0] = A[j, j] = s.Rational(5,4)
        A[0, j] = A[j, 0] = s.Rational(3,4)
        return A
    def dim(gens):
        rows = []
        for A, b in gens:
            assert A.T*eta*A == eta
            rows.extend(L*A-A*L)
            rows.extend(L*b+w-A*w)
        return 10-s.Matrix(rows).jacobian(fields).rank()
    g = [(boost(1), zero), (boost(2), zero)]
    assert dim(g) == 1
    assert dim(g+[(s.diag(1,1,1,-1),zero)]) == 0
    h = [(boost(1)**2, zero), (E, 200*E.col(2)), (E, 200*E.col(3))]
    assert dim(h) == 3
    # A half boost of rapidity log(2) tests the same invariant subspace.
    assert dim(h+[(boost(1)*s.diag(1,1,-1,-1),zero),
                  (s.diag(1,-1,1,-1),100*(E.col(2)+E.col(3)))]) == 0
    print("Affine Killing invariants: 1 to 0 and 3 to 0")


def free_group():
    # Use twice the actual spatial coordinates so all translations are integral.
    per = (2, 400, 400)
    A = ((1,-1,-1), (1,0,0))
    D = ((-1,1,-1), (0,200,200))
    Id = ((1,1,1), (0,0,0))
    def compose(g, h):
        return (tuple(g[0][j]*h[0][j] for j in range(3)),
                tuple((g[0][j]*h[1][j]+g[1][j])%per[j] for j in range(3)))
    group = {Id, A, D, compose(A,D)}
    assert len(group) == 4
    orbit = set()
    for g in group:
        assert compose(g,g) == Id
        assert all(compose(g,h) in group for h in group)
        assert s.prod(g[0]) == 1
        if g != Id:
            assert any(g[0][j] == 1 and 2*g[1][j] == per[j] for j in range(3))
        orbit.add(tuple((g[0][j]*50+g[1][j]//2)%200 for j in (1,2)))
    assert orbit == set(product((50,150), repeat=2))
    print("Free action and disk orbit verified", sorted(orbit))


def ends():
    r = s.symbols("r", positive=True)
    # Both are flat Lorentz cones. The sectional curvatures of the
    # spacelike cone and radial planes vanish.
    assert (-1+s.diff(r, r)**2)/r**2 == 0
    assert s.diff(r, r, 2)/r == 0
    shape = -s.diff(r**2*I[:2,:2], r)/(2*r**2)
    assert shape.trace() == -2/r
    assert shape-shape.trace()*s.eye(2)/2 == s.zeros(2)
    assert -s.diff(shape.trace(),r)+s.trace(shape*shape) == 0
    jac = s.Matrix([[1/r, 0], [-1/r**2, 1]])
    assert jac.T*s.diag(-1,r**2)*jac == s.Matrix([[0,-1],[-1,r**2]])
    delta = .001
    R = (1+delta)/(1-delta)
    v = R*exp(2*acosh(R))
    alpha = -log2(v/(1+v))
    assert 2 < 2/alpha < 3
    print("Zero shear, vacuum focusing, smooth critical extension, exponent", 2/alpha)


if __name__ == "__main__":
    af_input()
    affine_holonomy()
    free_group()
    ends()
