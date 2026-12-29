"""Exact checks for the stationary-limit calculations.

Run with Python 3 and SymPy. These are tests of the formulas and examples.
They do not prove smooth unique continuation or the global rigidity conjecture.
"""
from itertools import product
from random import Random

from sympy import I, Matrix, Rational, diff, expand, eye, zeros, symbols


def check(actual, expected, message):
    if actual != expected:
        raise AssertionError(f"{message}\nfound {actual}\nexpected {expected}")


def spacetime_twojet(n, X, A, h, coords):
    """In order t,z,x_1,...,x_n. No field equations are imposed."""
    metric = zeros(n+2)
    metric[0, 0] = X
    metric[0, 1] = metric[1, 0] = 1
    metric[0, 2:] = -A.T
    metric[2:, 0] = -A
    metric[2:, 2:] = h
    dx = [metric.diff(c) for c in coords]
    d2x = [[v.diff(c) for c in coords] for v in dx]
    origin = {c: 0 for c in coords}
    return (metric.xreplace(origin), [v.xreplace(origin) for v in dx],
            [[v.xreplace(origin) for v in row] for row in d2x])


def ricci(g, dg, ddg):
    """Coordinate connection and Ricci tensor via the metric jet."""
    d = g.rows
    r = range(d)
    inv = g.inv()
    dinv = [-inv * dg[k] * inv for k in r]
    # lowered Christoffels as columns C_ij, then Gamma^a_ij and partials
    low = {(i, j): Matrix([dg[i][j, a]+dg[j][i, a]-dg[a][i, j]
                           for a in r]) / 2 for i, j in product(r, repeat=2)}
    gamma = {ij: inv * v for ij, v in low.items()}
    def partial(k, a, i, j):
        return (dinv[k][a, :] * low[i, j])[0] + sum(
            inv[a, b] * (ddg[k][i][b, j] + ddg[k][j][b, i] - ddg[k][b][i, j])
            for b in r) / 2
    def R(i, j):
        return sum(partial(k, k, i, j) - partial(j, k, i, k) +
                   sum(gamma[k, m][k]*gamma[i, j][m] -
                       gamma[j, m][k]*gamma[i, k][m] for m in r) for k in r)
    return Matrix(d, d, R)


def direct_divergence(g, dg, ddg):
    """Divergence of d(T flat) without passing through the horizontal frame."""
    d = g.rows
    inv = g.inv()
    partial = Matrix(d, d, lambda i, j: dg[i][0, j])
    F = partial - partial.T
    result = zeros(d, 1)
    for k in range(d):
        dinv = -inv * dg[k] * inv
        dpartial = Matrix(d, d, lambda i, j: ddg[k][i][0, j])
        dup = (dinv * F * inv + inv * (dpartial-dpartial.T) * inv
               + inv * F * dinv)
        weight = (inv * dg[k]).trace() / 2
        result += (dup + weight*inv*F*inv)[k, :].T
    return result


def horizontal(n, X, A, h, coords):
    """Right sides of the horizontal identities with variable screen metric."""
    z = coords[1]
    xs = coords[2:]
    r = range(n)
    origin = {c: 0 for c in coords}
    def value(v):
        return v.xreplace(origin)
    def E(i, f):
        return diff(f, xs[i]) + A[i] * diff(f, z)
    p = Matrix([E(i, X) for i in r])
    a = A.diff(z)
    B = Matrix(n, n, lambda i, j: E(i, A[j]) - E(j, A[i]))
    k = diff(X, z)
    q = p-X*a
    for i, j in product(r, repeat=2):
        check(value(E(i, p[j])-E(j, p[i])-B[i, j]*k), 0, "horizontal curl")
        for l in r:
            cyc = [(i, j, l), (j, l, i), (l, i, j)]
            defect = sum(E(i1, B[j1, l1])-a[i1]*B[j1, l1]
                         for i1, j1, l1 in cyc)
            check(value(defect), 0, "Jacobi identity")
    check(value(q.diff(z)-Matrix([E(i, k) for i in r])+X*a.diff(z)),
          zeros(n, 1), "N q cancellation")
    H = value(h).inv()
    mu = lambda dh: (H * dh).trace() / 2
    Bup, qup = H * value(B) * H, H * value(q)
    dhz = value(h.diff(z))
    dq = lambda Dq, Dh: H * (Dq - Dh * qup)
    def dB(DB, Dh):
        return H * DB * H - H * Dh * Bup - Bup * Dh * H
    sN = - (value(B).T * Bup).trace() / 2
    sh = -dq(value(q.diff(z)), dhz) - mu(dhz)*qup
    for i in r:
        Dhi = value(E(i, h))
        sN += dq(value(E(i, q)), Dhi)[i] + mu(Dhi)*qup[i]
        sh -= (dB(value(E(i, B)), Dhi) + (mu(Dhi)+value(a[i]))*Bup)[i, :].T
    return sN, sh


def check_jet(n, X, A, h, coords, vacuum=False):
    g, dg, ddg = spacetime_twojet(n, X, A, h, coords)
    check(g.det(), -g[2:, 2:].det(), "null gauge density")
    S = direct_divergence(g, dg, ddg)
    R = ricci(g, dg, ddg)
    check(S, -2 * g.inv()*R[:, 0], "Killing-Maxwell identity")
    if vacuum:
        check(R, zeros(n+2), "example Ricci tensor")
    fN, fh = horizontal(n, X, A, h, coords)
    check(S[1]+(g[0, 2:]*S[2:, 0])[0], fN, "N coefficient")
    check(S[2:, 0], fh, "horizontal coefficients")


def random_jets():
    rng = Random(314159)
    total = 0
    for n in (2, 3, 4):
        cs = symbols(f"t z x0:{n}")
        def poly():
            return sum(rng.randrange(-4, 5) * u * v
                       for i, u in enumerate(cs[1:]) for v in (1,) + cs[1:i+2])
        for sign in (-1, 0, 1):
            x = sign + poly()
            a = Matrix([rng.randrange(-2, 3)+poly() for i in range(n)])
            seed = Matrix(n, n, lambda i, j: rng.randrange(-3, 4))
            dh = Matrix(n, n, lambda i, j: poly())
            h = eye(n)+seed.T*seed+dh+dh.T
            check_jet(n, x, a, h, cs)
            total += 1
    print(f"{total} off-shell metric jets in spacetime dimensions 4, 5 and 6 passed")


def examples():
    # Evaluate the complete polynomial jet at a symbolic base point by translating
    # the coordinates. Equality as polynomials checks the whole family.
    cs = symbols("t z x y w", real=True)
    z, x, y = cs[1:4]
    u, v, q, b, c = symbols("u v q b c", real=True)
    a = zeros(3, 1)
    h = eye(3)
    check_jet(3, 0*x, a, h, cs, True)
    check_jet(3, c*(z+q), a, h, cs, True)
    for m in (2, 3, 7):
        H = expand((x+u+I*(y+v))**m).as_real_imag()[0]
        check(expand(diff(H, x, 2)+diff(H, y, 2)), 0, "harmonic profile")
        check_jet(3, H, a, h, cs, True)
    # Constant screen curl. The sign of g(T,T) does not change at x=0.
    a = Matrix([0, b*(x+u), 0])
    check_jet(3, b**2*(x+u)**2/2, a, h, cs, True)
    print("Six vacuum families passed, including arbitrary scale and a critical wall")


def clifford(n):
    # Clifford action e^i wedge - contraction on the full exterior algebra.
    eye_n = eye(2**n)
    cc = []
    for i in range(n):
        op = zeros(2**n)
        for mask in range(2**n):
            sign = (-1)**((mask & ((1 << i)-1)).bit_count())
            op[mask ^ (1 << i), mask] = -sign if mask & (1 << i) else sign
        check(op.T, -op, "skew-adjoint Clifford multiplication")
        cc.append(op)
    for i, j in product(range(n), repeat=2):
        check(cc[i]*cc[j]+cc[j]*cc[i], -2*int(i == j)*eye_n, "Clifford relation")
    theta = [Rational(2*i, 1+sum(j*j for j in range(1, n))) for i in range(1, n)]
    theta += [1-sum(theta[i]*int(i+1) for i in range(n-1))]
    check(sum(v**2 for v in theta), 1, "unit covector")
    radial = sum((theta[i]*cc[i] for i in range(n)), zeros(2**n))
    div = zeros(2**n)
    for i, op in enumerate(cc):
        ci = -radial*op-theta[i]*eye_n
        check(ci.T, -ci, "tangential angular symbol")
        div -= (op-theta[i]*radial)*op+(1-theta[i]**2)*eye_n
    check(div, zeros(2**n), "vanishing angular divergence")


def radial_graph():
    # Nonconstant curvature and z-dependence, with a prescribed radial lift.
    x, y, w, z = symbols("x y w z")
    ys = (x, y, w)
    H = x + x*y + w**3
    b = Matrix([y*w - w*x, -x*w + w*y, x*x - y*y])
    check(expand(b.dot(Matrix(ys))), 0, "radial condition")
    a = Matrix([1 + w, x*y, y + 1])
    DH = Matrix([diff(H, u) for u in ys])
    A = DH + b + (z-H)*a
    v = DH - A.subs(z, H)
    def E(i, u):
        return diff(u, ys[i])+A[i]*diff(u, z)
    B = Matrix(3, 3, lambda i, j: E(i, A[j])-E(j, A[i])).subs(z, H)
    for i in range(3):
        defect = v[i] + sum(u*(diff(v[i], u)+B[j, i]-a[j]*v[i])
                            for j, u in enumerate(ys))
        check(expand(defect), 0, "radial transport")
    print("Polynomial radial graph with nonintegrable screen passed")


def rotating_interface():
    # Rotating coordinates in flat spacetime. Translations do not commute with T.
    from sympy import cos, sin, simplify
    t, rho, ang, u, v = cs = symbols("t rho phi u v", real=True)
    r = 1 + rho
    g = eye(5)
    g[0, 0] = r*r-1
    g[2, 2] = g[0, 2] = g[2, 0] = r*r
    X = g[0, 0]
    dX = diff(X, rho)
    hess_minus_X_TT = -dX*dX/2
    check(hess_minus_X_TT.subs(rho, 0), -2, "orientation at regular level")
    zs = [Matrix([0, cos(ang+t), -sin(ang+t)/r, 0, 0]),
          Matrix([0, sin(ang+t), cos(ang+t)/r, 0, 0])]
    for i, Z in enumerate(zs):
        jac = Z.jacobian(cs)
        pi = jac.T*g + g*jac + Z[1]*g.diff(rho)
        check(pi.applyfunc(simplify), zeros(5), "Killing translations")
        check(Z.diff(t), (2*i-1)*zs[1-i], "bracket with T")
        horizontal = (0, 2, 3, 4)
        dz = -g.extract(horizontal, horizontal).inv()*Matrix(
            [diff(Z[1], cs[j]) for j in horizontal])
        check((dz-Z.extract(horizontal, [0]).diff(rho)).applyfunc(simplify),
              zeros(4, 1), "Gaussian extension")
    print("Noncommuting fields in rotating flat coordinates passed")


if __name__ == "__main__":
    for dimension in (2, 3, 4):
        clifford(dimension)
    print("Clifford and radial symbol checks passed")
    radial_graph()
    rotating_interface()
    random_jets()
    examples()
