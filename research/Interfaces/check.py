"""Exact checks for one-sided metric, corner and curvature computations."""
from math import comb
from itertools import product
from sympy import Function, Matrix, Rational, diff, eye, simplify, symbols, zeros


def equal(actual, expected, name):
    diff_value = actual - expected
    if hasattr(diff_value, "rows"):
        error = diff_value.applyfunc(simplify)
        if error == zeros(error.rows, error.cols):
            return
    else:
        error = simplify(diff_value)
        if error == 0:
            return
    raise AssertionError(f"{name} defect {error}")


def coordinate_geometry(g, coords):
    n = len(coords)
    inv = g.inv()
    gamma = {}
    for a, i, j in product(range(n), repeat=3):
        gamma[a, i, j] = simplify(sum(
            inv[a, k]*(diff(g[k, i], coords[j])+diff(g[k, j], coords[i])
                       - diff(g[i, j], coords[k]))/2
            for k in range(n)))
    curvature = {}
    # R^a_{b i j} is ([nabla_i,nabla_j] partial_b)^a.
    for a, b, i, j in product(range(n), repeat=4):
        q = (diff(gamma[a, j, b], coords[i])-diff(gamma[a, i, b], coords[j])
             + sum(gamma[a, i, k]*gamma[k, j, b] - gamma[a, j, k]*gamma[k, i, b]
                   for k in range(n)))
        curvature[a, b, i, j] = simplify(q)
    ric = Matrix(n, n, lambda b, j: sum(curvature[a, b, a, j] for a in range(n)))
    equal(ric, zeros(n), "vacuum")
    return gamma, curvature


def models():
    u, v, x, y, z, a = symbols("u v x y z a", real=True)
    coords = u, v, x, y, z
    g0 = eye(5)
    g0[0, 0] = g0[1, 1] = 0
    g0[0, 1] = g0[1, 0] = 1
    g = g0.copy()
    g[0, 0] = a**2*x**2/2
    g[0, 3] = g[3, 0] = -a*x
    coordinate_geometry(g, coords)
    G = g.extract([0, 3], [0, 3])
    equal(G.det(), -a**2*x**2/2, "null span")
    equal(G.inv()*Matrix([1, 0]), Matrix([-2/(a*x)**2, -2/(a*x)]), "projection")

    h = g0.copy()
    f = Function("f")(u)
    h[0, 0] = f*(x**2-y**2)
    connection, curvature = coordinate_geometry(h, coords)
    if any(connection[0, i, j] != 0 for i, j in product(range(5), repeat=2)):
        raise AssertionError("du is not parallel")
    forms = []
    for a in [2, 3]:
        t = zeros(5)
        t[0, a] = 1
        t[a, 0] = -1
        forms.append(t)
        for i, j, k in product(range(5), repeat=3):
            q = sum(connection[m, k, i]*t[m, j]+connection[m, k, j]*t[i, m]
                    for m in range(5))
            equal(q, 0, "parallel forms")
    t, w = forms
    for a, b, i, j in product(range(5), repeat=4):
        R = sum(h[a, m]*curvature[m, b, i, j] for m in range(5))
        equal(R, f*(w[a, b]*w[i, j]-t[a, b]*t[i, j]), "plane wave")
    print("Both vacuum models, projection, 625 curvature entries and parallel forms passed")


def boost():
    U, V, k, f = symbols("U V k f", nonzero=True)
    b = Matrix(symbols("b0:3"))
    h = Matrix([[2, 1, 0], [1, 4, 1], [0, 1, 6]])
    r = U*V
    g = zeros(5)
    g[0, 0] = -2*k*r+r**2*f
    g[0, 1] = g[1, 0] = 1
    g[0, 2:] = r*b.T
    g[2:, 0] = r*b
    g[2:, 2:] = h
    jac = eye(5)
    jac[:2, :2] = Matrix([[0, 1/(k*V)], [V, U]])
    new = zeros(5)
    new[0, 1] = new[1, 0] = 1/k
    new[1, 1] = U**2*f/k**2
    new[1, 2:] = U*b.T/k
    new[2:, 1] = U*b/k
    new[2:, 2:] = h
    equal(jac.T*g*jac, new, "boost pullback")
    equal(new.det(), -h.det()/k**2, "nondegenerate at corner")
    print("Boost pullback and determinant passed on both signs")


def corners():
    s, h, C = symbols("s h C", nonzero=True)
    g = Matrix([[0, 1/h], [1/h, 0]])
    n = Matrix([1, 1])
    tangent = Matrix([s, -s])
    equal((n.T*g.inv()*n)[0], 2*h, "corner normal")
    equal((tangent.T*g*tangent)[0], -2*s*s/h, "corner tangent")
    hess = Matrix([[0, -C], [-C, 0]])
    equal((tangent.T*hess*tangent)[0], 2*C*s*s, "corner contribution")
    # At a two-sheet point enumerate occupied half-face sets in cyclic order.
    counts = {"empty": 0, "one": 0, "adjacent": 0, "opposite": 0}
    for b in product((False, True), repeat=4):
        if not any(b):
            counts["empty"] += 1
        elif sum(b) == 1:
            counts["one"] += 1
        elif b[0] and b[2] or b[1] and b[3]:
            counts["opposite"] += 1
        else:
            if sum(b) != 2:
                raise AssertionError("invalid arrangement")
            counts["adjacent"] += 1
    if counts != {"empty": 1, "one": 4, "adjacent": 4, "opposite": 7}:
        raise AssertionError("face enumeration")
    print("Null corner signs and all 16 half-face patterns passed")


def coefficients():
    for j in range(101):
        for i in range(j+1):
            coeff = sum((j+4-a)*comb(a, i) for a in range(i, j))
            equal(Rational(coeff), comb(j+1, i+2)+4*comb(j, i+1), "commutator sum")
            if coeff > 5*comb(j+1, i+2):
                raise AssertionError("hockey stick bound")
            if (coeff+comb(j, i))*(i+1)**2 > 6*(j+1)**2*comb(j, i):
                raise AssertionError("weighted bound")
    print("All 5151 commutator coefficient tests through derivative order 100 passed")


if __name__ == "__main__":
    models()
    boost()
    corners()
    coefficients()
