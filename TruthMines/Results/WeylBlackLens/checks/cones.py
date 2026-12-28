"""The two reciprocal face tests, including non-unit angles."""

import sys
from pathlib import Path

from sympy import Matrix, S, diag, eye, sqrt, symbols
from sympy import Rational as Q

from jet import ZERO
from vacua import check

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "VacuumLens" / "checks"))
from transfer import C, Data, clean, eq, exchange, products, residue, w
from vacuum import infinity


def er(u, v, lam, nu, symbolic=False):
    # Emparan–Reall, hep-th/0608012, (14)–(17),(23), R=1.
    scale = sqrt(1 - lam) / (1 - nu)
    boost = sqrt(lam * (lam - nu) * (1 + lam) / (1 - lam))
    fu, fv = 1 + lam * u, 1 + lam * v
    gu = (1 - u**2) * (1 + nu * u)
    gv = (1 - v**2) * (1 + nu * v)
    base = fu / (u - v) ** 2
    x = scale**2 * (1 - u * v) * (2 + nu * (u + v)) / (u - v) ** 2
    q = -fv / fu
    shift = -boost * scale * (1 + v) / fv
    s = q * shift
    g11 = q * shift**2 - base * gv * scale**2 / fv
    g22 = gu * scale**2 / (u - v) ** 2
    if symbolic:
        return q, g11, g22, x
    y = 2 * scale**2 * (-gu * gv).root() / (u - v) ** 2
    g = [[q, s, ZERO], [s, g11, ZERO], [ZERO, ZERO, g22]]
    return g, [base / gu, -base / gv], y, x


def face_identities():
    """All ER parameters with 0 < nu <= lam < 1, before imposing balance.

    r^2 is the corner lapse squared and ratio is the opening divided by r.
    The surviving angular mixed term vanishes at the corner, so it does
    not enter the first derivative of either surviving determinant.
    """
    u, v, lam, nu = symbols("u v lam nu")
    q, free, axis, x = er(u, v, lam, nu, True)
    z = {u: 1, v: -1}
    lapse2 = (1 - lam) / (1 + lam)
    ratio = (1 + nu) / (1 - nu)
    eq(-q.subs(z), lapse2)
    eq(free.subs(z), 0)
    eq(axis.subs(z), 0)
    outward = clean((axis.diff(u) / x.diff(u)).subs(z))
    inward = clean((-free.diff(v) / x.diff(v)).subs(z))
    eq(outward, ratio)
    eq(inward * ratio * lapse2, 1)
    # Undoubled z, as in arXiv:2012.00381v2 (35)–(37).
    hD = clean((2 * (q * free).diff(v) / x.diff(v)).subs(z))
    hR = clean((2 * (q * axis).diff(u) / x.diff(u)).subs(z))
    eq(hD, 2 / ratio)
    eq(hR, -2 * ratio * lapse2)
    angle2 = ratio**2 * lapse2
    eq(2 * ratio * lapse2 * (-1 / hD - 1 / hR), 1 - angle2)
    eq(1 - angle2, 2 * ((1 + nu**2) * lam - 2 * nu) / ((1 + lam) * (1 - nu) ** 2))
    print("ER symbolic face slopes and signed residue sum verified")


def angles(lam, nu, expected):
    """Compute the lapse, slopes, endpoints and charges from the metric."""
    u, v = symbols("u v")
    q, free, axis, x = er(u, v, lam, nu, True)
    z = {u: 1, v: -1}
    r = sqrt(-q.subs(z))
    # Ratio of the physical period (23) to the one required at u=1.
    alpha = sqrt(1 - lam) / (1 - nu) * (1 + nu) / sqrt(1 + lam)
    eq(alpha, expected)
    eq((axis.diff(u) / x.diff(u)).subs(z), alpha / r)
    eq((-free.diff(v) / x.diff(v)).subs(z), 1 / (r * alpha))

    # Use the horizon and nut in Weyl coordinates. ER (30),(35)–(36).
    mass = 2 * lam / (1 - nu)
    x0, x1 = (x.subs({u: i, v: -1 / nu}) for i in (-1, 1))
    h = (x1 - x0) / mass
    d = (x.subs(z) - x1) / mass
    om = sqrt(mass * (lam - nu) / (lam * (1 + lam)))
    spin = 2 * sqrt(lam * (lam - nu) * (1 + lam)) / (1 - nu) ** 2 / mass ** Q(3, 2)
    eq(h + om * spin, 1)
    eq(spin, om * (1 + d))
    data = Data("ER", Matrix([om, 0]), Matrix([spin, 0]), h, d, S.Zero, S.Zero, True)
    F, G, _, _, _ = products(data)
    # Put the finite axis on the left, in the orientation of the theorem.
    Z, Y = exchange, C * exchange * C
    F, G = clean(Z * G.subs(w, h - w) * Z), clean(Y * F.subs(w, h - w) * Y)
    L = -d
    a, z, xi, b, eta, _, _, _, ell, T = infinity(F, G, Matrix([0, -spin]), [L, 0, h], h)
    eq(G[0, 0].subs(w, L), 1 / r**2)
    eq(xi[L] ** 2, 1 / (alpha * r))
    eq(eta[L] ** 2, r / alpha)
    p, f = a[L] / xi[L], z[L] / xi[L]
    X = Matrix([[-1, 0, p], [0, -1, f], [0, 0, w - L]])
    M = clean(X * F * X.T)
    W = clean(X.inv().T * C * G * C * X.inv())
    eq(M * W, eye(3))
    eq(M.subs(w, L), diag(r**2, 0, 0))
    eq(M.diff(w)[1:, 1:].subs(w, L), diag(alpha / r, -1 / (alpha * r)))
    eq(residue(W, L), diag(0, r / alpha, -alpha * r))
    eq(ell, (h + d) * p**2 / (alpha * r) + h * a[0] ** 2)
    eq(h + ell + T, 1)
    eq(T, h * b[h] ** 2)
    if alpha != 1:
        assert clean(xi[L] ** 2 - alpha / r) != 0
    print("ER opening, lapse, h, d", alpha, r, h, d)


def scales():
    """The angular factor in the correlated projection cannot be omitted."""
    a, r, m, n, u, p = symbols("a r m n u p")
    # Multiply the comparison of capacities by m n r / a.
    gap = n * (a - m * u) * (p + a * r) - m * (1 - n * u) * (p + r)
    eq(gap, (a * n - m) * (p + a * r) - m * (1 - a) * r * (1 - n * u))
    # A determinant test with non-orthogonal generators, in both frames.
    j, b = symbols("j b")
    frame = Matrix([[0, 1], [1, j]])
    angular = frame.inv().T * Matrix([[-1 / (a * r), b], [b, a / r]]) * frame.inv()
    eq(angular.det() + 1 / r**2, -(b**2))
    jet = angular.subs(b, 0)
    eq(jet[0, 0], (a**2 - j**2) / (a * r))
    eq(jet.inv()[1, 1], -(a**2 - j**2) * r / a)
    count = 0
    for aperture in (Q(1, 4), Q(2, 3), Q(5, 6), S.One):
        for radius in (Q(1, 7), Q(1, 3), Q(5, 8)):
            for cost in (S.Zero, Q(1, 3), Q(3, 2)):
                N = 1 / radius - 1 - cost
                M = aperture / radius - 1 - cost
                if M <= 0:
                    continue
                for x in (S.Half, S.One, Q(3, 4)):
                    P = 1 - x * aperture * radius
                    U = P - 1 + radius
                    W = radius / (P + radius)
                    V = aperture * radius / (P + aperture * radius)
                    bound = (1 - N * U) / (N * W)
                    assert bound > 0 and V <= W
                    assert bound / aperture**2 * M * V <= 1 - M * U / aperture
                    count += 1
    assert count >= 54
    print("Angle-dependent capacity and correlated projection", count, "exact tests")


def cones():
    face_identities()
    scales()
    nu = Q(1, 3)
    for lam, expected in [(Q(4, 5), Q(2, 3)), (Q(3, 5), S.One), (Q(8, 17), Q(6, 5))]:
        angles(lam, nu, expected)
        assert (
            check(er, 0, Q(-9, 8), lam, nu) < 0 < check(er, Q(-1, 3), Q(-5, 2), lam, nu)
        )


if __name__ == "__main__":
    cones()
