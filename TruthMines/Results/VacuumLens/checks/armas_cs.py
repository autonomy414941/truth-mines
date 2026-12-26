"""An interior Maxwell test from (S1.20), (S1.22), (S1.26)–(S1.31)."""

from functools import lru_cache
from itertools import combinations

from armas_poles import (
    H,
    K,
    Ophi,
    Opsi,
    W,
    Y,
    amp,
    ar,
    bounds,
    d,
    dp,
    idx,
    k,
    pair,
    phi,
    psi,
    r,
    sol,
    subsets,
    time,
    transform,
    x,
)
from sympy import Matrix, expand, prod, sqrt, zeros
from sympy import Rational as Q

params = [Y, d, d, d]
roots = [prod(sqrt(q - v) for q in x) for v in params]


def angular(i, j, n):
    """One of x, y at two distinct roots. Keep the y_i independent."""
    delta = x[i] - x[j]
    a1, a2 = 0, 0
    for A in subsets([1, 2, 3]):
        p, q = transform(i, j, A)
        weight = prod(-(sol[l] ** 2) for l in A)
        a2 += weight * delta**2 * (x[p] - params[1 - n]) * (x[q] - d) ** 2 / (x[p] - x[q]) ** 2
    for e in combinations(range(4), 2):
        m, l = e
        rest = idx - set(e)
        lam = sum(1 / (params[n] - x[o]) for o in rest) / 2
        a2 += (
            lam
            * (x[m] - x[l]) ** 2
            * pair(Y, rest)
            * pair(d, rest) ** 3
            * (1 - amp(e) ** 2)
            * sum(amp((m, z)) * amp((z, l)) * r(i, j, (m, z)) * r(i, j, (z, l)) for z in rest)
        )
        coeff = (
            delta
            * amp(e)
            * r(i, j, e)
            * pair(params[n], e)
            * prod(pair(params[z], rest) for z in idx - {n})
        )
        for A in subsets(rest if 0 in e else set(e)):
            p, q = transform(i, j, A)
            weight = prod(-(sol[o] ** 2) for o in A)
            a1 += (
                coeff
                * weight
                * (x[p] - params[1 - n] - (x[p] - x[m]) * (x[p] - x[l]) / (x[p] - x[q]))
            )
    return expand(a1), expand(-roots[n] * a2)


@lru_cache(None)
def samples(i, j):
    return Matrix([H(i, j), K(i, j), *angular(i, j, 0), *angular(i, j, 1)])


def interpolate(S, point, derivative=False):
    # Lagrange factors or their exact derivatives at point.
    for i in sorted(S):
        j, k1 = sorted(S - {i})
        num = 2 * point - x[j] - x[k1] if derivative else (point - x[j]) * (point - x[k1])
        yield i, num / ((x[i] - x[j]) * (x[i] - x[k1]))


def evaluate(u, v, du=False, dv=False):
    # The six polynomials have bidegree at most (2,2) by (S1.26).
    # Every off-diagonal sample has distinct root arguments.
    rows = {}
    for i in idx:
        rows[i] = sum(
            (fac * samples(i, j) for j, fac in interpolate(idx - {i}, v, dv)), zeros(6, 1)
        )

    def calc(ids):
        return sum((fac * rows[i] for i, fac in interpolate(ids, u, du)), zeros(6, 1)).applyfunc(
            expand
        )

    out = calc(idx - {3})
    assert out == calc(idx - {0})
    return out


def rotation(c, t):
    hp, kp, x1, x2, y1, y2 = c
    ht, kt, xb2, xb1, yb2, yb1 = t
    assert expand(kp + kt) == 0
    R = (
        (hp + 3 * k * kp) * Matrix([xb1, xb2])
        + (kp - 3 * k * ht) * Matrix([y1, y2])
        - k**2 * (3 * hp + k * kp) * Matrix([yb1, yb2])
        + k**2 * (k * ht - 3 * kp) * Matrix([x1, x2])
    )
    return hp - k**2 * ht + 2 * k * kp, hp * ht + kp**2, R


def rotation_derivative(c, t, dc, dt):
    # Rotation is bilinear in its scalar and angular entries.
    def replace(vec, alt):
        return vec[:2, :].col_join(alt[2:, :])

    C, _J, R1 = rotation(replace(dc, c), replace(dt, t))
    R2 = rotation(replace(c, dc), replace(t, dt))[2]
    Jd = dc[0] * t[0] + c[0] * dt[0] + 2 * c[1] * dc[1]
    return C, Jd, R1 + R2


def check(u, v):
    c, t = evaluate(u, v), evaluate(v, u)
    C, J, R = rotation(c, t)
    assert bounds(C)[0] > 0
    assert prod(bounds(J)) > 0

    # The constant outer gauge shift has zero derivative in u, v.
    def derivative(du):
        dz = evaluate(u, v, du, not du)
        dw = evaluate(v, u, not du, du)
        Cd, Jd, Rd = rotation_derivative(c, t, dz, dw)
        L = C.diff(k) / (2 * C)
        Ld = (Cd.diff(k) - 2 * L * Cd) / (2 * C)
        omega = R / J
        od = (Rd - omega * Jd) / J
        return sqrt(3) * Matrix([Ld, *(Ld * omega + L * od - od.diff(k) / 3)])

    frame = Matrix.hstack(time, phi, psi).applyfunc(expand)
    au, av = [frame.T * derivative(t) for t in [True, False]]
    out = []
    for i, j in combinations(range(3), 2):
        # Half the coefficient up to orientation, in canonical coordinates.
        lo, hi = bounds(au[i] * av[j] - au[j] * av[i])
        lower, upper = {(0, 1): (-3, -2), (0, 2): (2, 3), (1, 2): (280, 281)}[i, j]
        assert lower < lo <= hi < upper
        out.append(tuple(map(float, (lo, hi))))
    print("F wedge F, nonzero half-minors at", (u, v), out)


def axis_check():
    """Independently constrain the rotation one-form on three junctions."""
    frame = Matrix.hstack(time, phi, psi).applyfunc(expand)
    for p, q in ((0, 1), (0, 2), (1, 2)):
        _C, J, R = rotation(samples(p, q), samples(q, p))
        assert prod(bounds(J)) > 0
        vector = frame.T * Matrix([1, *(R / J)])
        test = [2 * vector[1] + vector[2]] if p == 0 else [vector[2]]
        if q == 1:
            test += [vector[1]]
        if q == 2:
            test += [vector[0] + Ophi * vector[1] + Opsi * vector[2]]
        for val in test:
            lo, hi = bounds(val)
            print("rod contraction", p, q, float(lo), float(hi))
            assert -Q("1e-8") < lo <= 0 <= hi < Q("1e-8")
    # (S3.28). Differentiate before imposing the charging equation.
    e = -(k + (1 - k**2) * (W.diff(k) / W - dp.diff(k) / dp)) / sqrt(3)
    disc = 2 * sqrt(32604) * ar.cubic(k).diff(k) / sqrt(3)
    for val, low, high in ((e, ".60162", ".60163"), (disc, "199.21", "199.22")):
        lo, hi = bounds(val)
        assert Q(low) < lo <= hi < Q(high)
        print("potential", tuple(map(float, (lo, hi))))


if __name__ == "__main__":
    axis_check()
    check(Q(-2), Q(-1, 2))
