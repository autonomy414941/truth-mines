"""Metric-level controls for the two allowed horizon types, both spins active."""

from sympy import Float, simplify, sqrt, sympify
from sympy import Rational as Q

from geometry import test_geometry
from jet import ZERO, Jet, axes, compose, invert, matrix


def mp(u, v, mu, a, b, horizon=False):
    # arXiv:1111.1903, (1.66)–(1.68), u=r², v=cos(2θ).
    assert mu >= (abs(a) + abs(b)) ** 2 and (horizon or -1 < v.x < 1)
    s, c = (1 - v) / 2, (1 + v) / 2
    sig = u + a * a * c + b * b * s
    delta = (u + a * a) * (u + b * b) - mu * u
    centre = u + (a * a + b * b - mu) / 2
    assert horizon or (centre.x > 0 and delta.x > 0)
    vec = [1, a * s, b * c]
    diag = [-1, (u + a * a) * s, (u + b * b) * c]
    g = matrix(lambda i, j: mu / sig * vec[i] * vec[j] + (diag[i] if i == j else 0))
    if horizon:
        return g
    h = [sig / (4 * delta), sig / (4 * (1 - v**2))]
    return g, h, (delta * (1 - v**2)).root(), centre * v


def ring(u, v, k, l, n, horizon=False):
    # hep-th/0612005 (1)–(4), (7), with the overall signature reversed.
    assert 0 <= n < 1 and 2 * sqrt(n) <= l < 1 + n and (horizon or -1 < u.x < 1)
    assert horizon or -2 / (l + sqrt(l * l - 4 * n)) < v.x < -1
    r, m = 1 - n, 1 - l * l - n * n

    def G(x):
        return (1 - x**2) * (1 + l * x + n * x**2)

    def H(x, y):
        return (
            1
            + l * l
            - n * n
            + 2 * l * n * (1 - x**2) * y
            + 2 * l * x * (1 - n * n * y**2)
            + x**2 * y**2 * n * m
        )

    def F(x, y):
        return (
            2
            * k
            * k
            / ((x - y) ** 2 * r * r)
            * (
                G(x)
                * (1 - y**2)
                * ((r * r - l * l) * (1 + n) + y * l * (1 - l * l + 2 * n - 3 * n * n))
                + G(y)
                * (
                    2 * l * l
                    + x * l * (r * r + l * l)
                    + x**2 * (r * r - l * l) * (1 + n)
                    + x**3 * l * (1 - l * l - 3 * n * n + 2 * n**3)
                    + x**4 * r * n * m
                )
            )
        )

    J = (
        2
        * k
        * k
        * (1 - u**2)
        * (1 - v**2)
        * l
        * sqrt(n)
        / ((u - v) * r * r)
        * (1 + l * l - n * n + 2 * (u + v) * l * n - u * v * n * m)
    )
    h0, ht = H(u, v), H(v, u)
    coeff = -2 * k * l * sqrt((1 + n) ** 2 - l * l) / ht
    phi = (
        coeff
        * (1 + v)
        / (1 - l + n)
        * (1 + l - n + u**2 * v * n * (1 - l - n) + 2 * n * u * (1 - v))
    )
    psi = coeff * (1 - u**2) * v * sqrt(n)
    w = [1, phi, psi]
    D = [[ZERO] * 3, [ZERO, -F(u, v), -J], [ZERO, -J, F(v, u)]]
    g = matrix(lambda i, j: -ht / h0 * w[i] * w[j] + D[i][j] / ht)
    if horizon:
        return g
    base = 2 * k * k * h0 / ((u - v) ** 2 * r * r)
    y = 4 * k * k * (-G(u) * G(v)).root() / ((u - v) ** 2 * r)
    x = 2 * k * k * (1 - u * v) * (2 + (u + v) * l + 2 * u * v * n) / ((u - v) ** 2 * r)
    return g, [base / G(u), -base / G(v)], y, x


def zero(z):
    assert not sympify(z).has(Float) and simplify(z) == 0, z


def positive(z):
    assert not sympify(z).has(Float) and simplify(z) > 0, z


def check(model, *point):
    u, v, *params = map(sympify, point)
    g, h, y, x = model(Jet(u, 1), Jet(v, 0, 1), *params)
    _, _, R, D, matter = test_geometry(g, h, y, zero, positive)
    for row in R:
        for z in row:
            zero(z)
    for row in D:
        for z in row:
            zero(z.x)
    zero(matter)

    # Test Weyl derivatives too, without inferring conformality from the PDE.
    J = y.d(3) * x.d(4) - y.d(4) * x.d(3)
    dy = [x.d(4) / J, -x.d(3) / J]
    dx = [-y.d(4) / J, y.d(3) / J]
    zero(sum(h[i].x * dy[i].x * dx[i].x for i in (0, 1)))
    zero(sum(h[i].x * (dy[i].x ** 2 - dx[i].x ** 2) for i in (0, 1)))

    def derivative(p, f):
        return p[0] * f.d(3) + p[1] * f.d(4)

    q = invert(g)[1]

    def current(p):
        return compose(matrix(lambda i, j: y * derivative(p, g[i][j])), q)

    U, V = current(dy), current(dx)
    uv, vu = compose(U, V), compose(V, U)
    comm = []
    for i in axes:
        for j in axes:
            a, b = U[i][j], V[i][j]
            zero((derivative(dy, a) + derivative(dx, b)).x)
            c = uv[i][j] - vu[i][j]
            zero((y * (derivative(dy, b) - derivative(dx, a)) - b - c).x)
            comm.append(c.x)
    # Reversing the commutator would fail for these rotating data.
    assert any(simplify(z) != 0 for z in comm)
    print(model.__name__, tuple(point), "Ric=0, D=0, source=0, g_tt", g[0][0].x)
    return g[0][0].x


def vacua():
    # For each family, the two sample lists are extremal and nonextremal.
    # Each list separately straddles the ergosurface.
    for model, extreme, regular in (
        (
            mp,
            [
                (5, Q(-1, 2), 9, 1, -2),
                (13, Q(1, 2), 9, 1, -2),
                (3, 0, 9, 1, 2),
            ],
            [
                (11, Q(1, 3), 12, 1, 2),
                (7, Q(-1, 5), 12, 1, 2),
                (30, Q(2, 3), 12, -2, 1),
            ],
        ),
        (
            ring,
            [
                (0, Q(-9, 8), 1, Q(1, 2), Q(1, 16)),
                (Q(-1, 2), Q(-7, 2), 1, Q(1, 2), Q(1, 16)),
            ],
            [
                (Q(-2, 3), Q(-21, 20), 2, Q(51, 80), Q(1, 16)),
                (Q(-1, 3), Q(-9, 5), 1, Q(51, 80), Q(1, 16)),
            ],
        ),
    ):
        for samples in (extreme, regular):
            clocks = [check(model, *sample) for sample in samples]
            assert min(clocks) < 0 < max(clocks)


if __name__ == "__main__":
    vacua()
