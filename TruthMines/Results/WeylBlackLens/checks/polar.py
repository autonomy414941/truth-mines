"""Whole-angle test of the leading polar current at two extremal horizons."""

from sympy import Matrix, Rational, Symbol, factor, zeros

from jet import Jet
from vacua import mp, ring


def check(g, scale, cosine, z):
    """Robust against a wrong projection or a singular angular contribution.

    Let r be the native radial displacement. R/r tends to the constant
    scale, x/R to cosine, y²/r² to D, with R the doubled Weyl radius.
    """
    D = scale**2 * (1 - cosine**2)
    rows = Matrix(3, 3, lambda i, j: factor(g[i][j].x))
    dr = Matrix(3, 3, lambda i, j: factor(g[i][j].u))
    drr = Matrix(3, 3, lambda i, j: factor(g[i][j].uu))
    adj = rows.adjugate().applyfunc(factor)
    dummy = Symbol("d")
    adjr = (rows + dummy * dr).adjugate().diff(dummy).subs(dummy, 0).applyfunc(factor)

    def vanishes(matrix):
        assert matrix.applyfunc(factor) == zeros(*matrix.shape)

    assert factor(rows.det()) == 0 and factor((adj * dr).trace()) == 0
    assert factor((adjr * dr + adj * drr).trace() + D / 2) == 0
    # The potential leading angular pole and the next coefficient both cancel.
    vanishes(rows.diff(z) * adj)
    vanishes(dr.diff(z) * adj + rows.diff(z) * adjr)

    n = (adj[:, 0] / adj[0, 0]).applyfunc(factor)
    assert n[0] == 1 and z not in n.free_symbols
    # Coefficient of 1/r in (y g_r g^-1) is 2 sqrt(D) K n^t/scale.
    pole = (-2 * scale / D * dr * adj).applyfunc(factor)
    K = pole[:, 0]
    assert K != zeros(3, 1)
    vanishes(pole - K * n.T)
    vanishes(n.T * K)
    for e in K:
        assert e.as_numer_denom()[1].as_poly(z).count_roots(-1, 1) == 0
    J = K.applyfunc(lambda e: factor(e * cosine.diff(z)).integrate((z, -1, 1)))
    print("horizon generator", list(n), "integrated profile", list(J))
    return J


def polar():
    s = Symbol("s", real=True)
    # First jet variable is the radial displacement in both cases.
    g = mp(Jet(Rational(2), 1), Jet(s), Rational(9), Rational(1), Rational(-2), True)
    assert check(g, 1, s, s) == Matrix([9, 9, -18])
    a = Rational(1, 4)
    g = ring(Jet(s), Jet(-1 / a, 1), Rational(1), 2 * a, a * a, True)
    jump = check(g, 4 * a * a / (1 - a * a), (a + s) / (1 + a * s), s)
    # (8M/(3π), −4Jφ/π, −4Jψ/π), hep-th/0612005 (12) with k=1.
    assert jump == Matrix([Rational(64, 9), -Rational(704, 45), -Rational(512, 135)])


if __name__ == "__main__":
    polar()
