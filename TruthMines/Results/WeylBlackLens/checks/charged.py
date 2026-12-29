"""Metric and gauge field on the nonextremal supergravity lens of 2612.22142v1."""

from itertools import permutations

from sympy import Rational as Q

from geometry import test_geometry
from interval import Box, box, encloses_zero, strictly_positive
from jet import ZERO, all5, axes, compose, matrix
from seed import G, branch, fields

root3 = box(3).root()


def metric(u0, v0, frame):
    k, P, detP = frame
    strictly_positive(detP)
    u, v, h, a, x, z, y, t, ht, _, zb, xb, tb, yb, Z, Zt, W = fields(u0, v0)
    C, J = h - k**2 * ht + 2 * k * a, h * ht + a**2

    strictly_positive(C.x)
    delta = u - v
    eta = [1]
    wprime = [ZERO]
    for i, ib, j, jb in ((x, xb, y, yb), (z, zb, t, tb)):
        # S1.30 and the beta derivative holding all seed data fixed.
        R = (
            (h + 3 * k * a) * ib
            + (a - 3 * k * ht) * j
            - k**2 * (3 * h + k * a) * jb
            + k**2 * (k * ht - 3 * a) * i
        )
        Rp = 3 * (
            a * ib - ht * j - (2 * k * h + k**2 * a) * jb + (k**2 * ht - 2 * k * a) * i
        )
        eta.append(R / J)
        wprime.append(Rp / J)
    ang = [[ZERO] * 3, [ZERO, Zt, W], [ZERO, W, -Z]]
    g = matrix(
        lambda i, j: -J / C**2 * eta[i] * eta[j] + C / (delta**2 * J) * ang[i][j]
    )
    P0 = matrix(lambda i, j: P[j][i])
    g = compose(P0, compose(g, P))
    b = [-C / (delta**2 * G(u)), C / (delta**2 * G(v))]
    rho = detP * (-G(u) * G(v)).root(Box.root) / delta**2
    # S1.31 modulo constant potentials. Only F=dA will be used.
    A = [root3 * ((a - k * ht) / C * eta[i] - wprime[i] / 3) for i in axes]
    A = [sum(A[i] * P[i][j] for i in axes) for j in axes] + [ZERO, ZERO]
    return g, b, rho, A


def matter_test(m, n, R, volume, A):
    """Check every Einstein and Maxwell–Chern–Simons component, (S2.21)."""
    F = matrix(lambda i, j: A[j].d(i) - A[i].d(j), 5)
    mixed = compose(F, n)
    up = compose(n, mixed)
    norm = sum(F[i][j].x * up[i][j].x for i in all5 for j in all5)
    for i in all5:
        for j in all5:
            stress = sum(mixed[i][k].x * F[j][k].x for k in all5)
            encloses_zero(2 * R[i][j] - stress + m[i][j].x * norm / 6)

    flux = [sum((volume * up[i][j]).d(i).x for i in all5) for j in all5]
    cs = [0] * 5
    for p in permutations(all5):
        j, a, b, c, d = p
        sign = (-1) ** sum(p[l] > p[k] for l in all5 for k in all5 if l < k)
        cs[j] += sign * F[a][b].x * F[c][d].x
    for j in all5:
        encloses_zero(4 * root3 * flux[j] - cs[j])
    return flux


def check(u, v, frame):
    g, b, rho, A = metric(u, v, frame)
    m, n, R, D, gap = test_geometry(
        g, b, 2 * rho, encloses_zero, strictly_positive, Box.root
    )
    flux = matter_test(m, n, R, rho * (b[0] * b[1]).root(Box.root), A)
    for z in (R[0][0], D[0][0].x, gap, -flux[0], flux[1], flux[2]):
        strictly_positive(z)
        z.tight()
    data = [R[0][0], D[0][0].x, gap, *flux[:3]]
    print("Armas", (u, v), "Ric_TT, D^0_0, lapse source, Maxwell flux derivatives")
    print([z.tight()[0] for z in data])
    return [g[0][0].x, *data]


def charged():
    frame = branch()
    clock, curvature, div, gap, flux, _, _ = check(Q(-2), Q(-1, 2), frame)
    strictly_positive(clock)
    curvature.between(Q(".00010981"), Q(".00010982"))
    div.between(Q("54.19"), Q("54.20"))
    gap.between(Q(".0014205"), Q(".0014206"))
    flux.between(-325, -324)
    clock, *_ = check(Q(-2001, 2000), Q(-1999, 2000), frame)
    strictly_positive(-clock)


if __name__ == "__main__":
    charged()
