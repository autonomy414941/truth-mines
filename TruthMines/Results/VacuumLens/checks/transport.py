"""Real BZ transport. Verify the scalar compatibility, arc, and pairing formulas."""

from sympy import Matrix, S, diag, eye, limit, oo, symbols
from transfer import C, dyad, eq


def flatness():
    r, m = symbols("rho mu", nonzero=True)
    den = r**2 + m**2
    a, b = r / den, m / den

    def dr(f):
        return f.diff(r) + f.diff(m) * 2 * r * m / den

    def dz(f):
        return f.diff(m) * (-2 * m**2) / den

    # Curvature dA-A wedge A reduces to -b*(U_rho+V_z).
    # Use V_rho-U_z=V/rho+[U,V]/rho for the right logarithmic derivative.
    eq(dr(b) + dz(a), 0)
    eq(dr(a) - dz(b) + a / r, 0)
    eq(a**2 + b**2, a / r)
    # Constant involution pairing needs the opposite root.
    other = -(r**2) / m
    eq(a + a.subs(m, other), 1 / r)
    eq(b + b.subs(m, other), 0)
    assert (a + a.subs(m, r**2 / m) - 1 / r).subs({r: 2, m: 1}) == 0
    assert (b + b.subs(m, r**2 / m)).subs({r: 2, m: 1}) != 0
    x, t, p, f, dp, df = symbols("x t p f dp df")
    X = Matrix([[-1, 0, p], [0, -1, f], [0, 0, 2 * (t - x)]])
    U = Matrix([[0, 0, -dp], [0, 0, -df], [0, 0, 2]])
    eq(2 * (t - x) * (X.diff(x) + dp * X.diff(p) + df * X.diff(f)), -U * X)
    print("BZ compatibility, pairing and open-rod transport PASS")


def arcs():
    a, d = symbols("tan_half_theta d", positive=True)
    sin = 2 * a / (1 + a**2)
    cos = (1 - a**2) / (1 + a**2)
    r = d * sin
    U = diag(0, 1 + cos, 1 - cos)
    V = diag(0, -sin, sin)
    for sign in [1, -1]:
        m = d * (sign - cos)
        u = d * (r * cos + m * sin) / (m**2 + r**2)
        v = d * (m * cos - r * sin) / (m**2 + r**2)
        eq(u, r / (2 * m))
        eq(v, -S.Half)
        eq(u * U + v * V, diag(0, 1 / a, 0) if sign == 1 else diag(0, 0, -a))
        # Solve the scalar last-row equation with initial value one.
        factor = (1 - sign * cos) / 2
        eq(factor.diff(a) * (1 + a**2) / 2, 2 * u * factor)
        eq(limit(factor, a, oo if sign == 1 else 0), 1)
        eq(2 * factor.subs(a, 1), 1)

    half = S.Half
    # Perturb all entries independently at the asymptotic orders.
    p = symbols("p:9")
    q = symbols("q:9")
    b, c = symbols("b c")
    D = diag(-1, -half, 2 * d + b) + Matrix(3, 3, p) / d
    E = diag(-1, -2 * d + c, -half) + Matrix(3, 3, q) / d
    x, y, z, j, k, l = symbols("x y z j k l")
    inv = Matrix(
        [
            [-1 + x / d, j / d**2, k / d**2],
            [j / d**2, 1 / d + y / d**2, l / d**3],
            [k / d**2, l / d**3, 1 / d + z / d**2],
        ]
    )
    eq((E.T * inv * D).applyfunc(lambda entry: limit(entry, d, oo)), C)
    print("Two semicircle equations and asymptotic pairing PASS")


def pairing():
    a, b, c, f, p = symbols("a b c f p")
    H = Matrix([[a, b], [b, c]])
    lam = -1 / H.det()
    tilt = Matrix([p, f, 1])
    F = -diag(H, 0) + lam * dyad(tilt)
    eq(F.det(), -1)
    Y = Matrix([[-1, 0, p], [0, -1, f], [0, 0, 1]])
    Z = diag(1, 1, -1) * Y
    eq(-Z.T * diag(H.inv(), 1 / lam) * Y * F, eye(3))
    wrong = -Y.T * diag(H.inv(), 1 / lam) * Y * F
    eq(wrong.det(), -1)
    print("Local opposite-sheet pairing and sign control PASS")


if __name__ == "__main__":
    flatness()
    arcs()
    pairing()
