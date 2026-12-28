"""Independent connection, cyclic divergence and lapse tests in native coordinates."""

from functools import lru_cache

from sympy import sqrt

from jet import ZERO, all5, axes, base, compose, invert, matrix


def extend(g, b):
    def entry(i, j):
        if i < 3 and j < 3:
            return g[i][j]
        return b[i - 3] if i == j else ZERO

    return matrix(entry, 5)


def ricci(m, n):
    """m is the full metric, n its inverse. No reduced equations here."""

    @lru_cache(None)
    def gamma(i, j, k):
        return (
            sum(n[i][l] * (m[l][k].d(j) + m[j][l].d(k) - m[j][k].d(l)) for l in all5)
            / 2
        )

    def entry(i, j):
        return sum(
            (gamma(k, i, j).d(k) - gamma(k, i, k).d(j)).x
            + sum(
                gamma(k, l, k).x * gamma(l, i, j).x
                - gamma(k, j, l).x * gamma(l, i, k).x
                for l in all5
            )
            for k in all5
        )

    return matrix(entry, 5)


def test_geometry(g, b, y, zero, positive, radical=sqrt):
    """Return the full tensors and the term omitted by a vacuum lapse calculation."""
    det, q = invert(g)
    for z in (det + y**2 / 4).components():
        zero(z)
    for z in (*b, y, g[1][1], g[1][1] * g[2][2] - g[1][2] ** 2, -q[0][0]):
        positive(z.x)
    m = extend(g, b)
    n = extend(q, [1 / bh for bh in b])
    R = ricci(m, n)
    # Weight Y sqrt(det b) b^{aa}. Equals Y in conformal Weyl coordinates.
    vol = y * (b[0] * b[1]).root(radical)
    s = -1 / q[0][0]
    positive(s.x)
    positive((g[0][0] + s).x)
    div = matrix(lambda i, j: ZERO)
    lhs, rhs = ZERO, ZERO
    for a in base:
        F = compose(matrix(lambda i, j, a=a: g[i][j].d(a)), q)
        w = vol / b[a - 3]
        div = matrix(
            lambda i, j, div=div, w=w, F=F, a=a: div[i][j] + (w * F[i][j]).d(a)
        )
        v = compose(q, F)
        p = compose(v, F)[0][0] + s * v[0][0] ** 2
        positive(p.x)
        lhs += (w * s.d(a)).d(a)
        rhs += w * (p + s * v[0][0] ** 2)
    product = compose(div, g)
    for i in axes:
        for j in axes:
            zero(2 * vol.x * R[i][j] + product[j][i].x)
    matter = -(s**2) * compose(q, div)[0][0]
    zero((lhs - s**2 * rhs - matter).x)
    # Same cyclic source, obtained by direct contraction of the full Ricci tensor.
    contracted = sum(q[0][i].x * R[i][j] * q[j][0].x for i in axes for j in axes)
    zero(matter.x - (2 * s**2 * vol).x * contracted)
    return m, n, R, div, matter.x
