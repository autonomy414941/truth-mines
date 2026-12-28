"""Confluent poles of the smooth extremal MP and PS limits."""

from sympy import Matrix, S, diag, eye, zeros
from sympy import Rational as Q

from transfer import C, Data, clean, dyad, eq, exchange, factor_vector, products, residue, w


def examples():
    for j, sign in [(Q(1, 2), 1), (Q(1, 3), -1), (Q(9, 25), 1)]:
        yield Data("MP", Matrix([1, sign]), Matrix([j, sign * (1 - j)]),
                   S.Zero, S.Zero, S.Zero, S.Zero, False)
    for u, sign in [(Q(1, 2), 1), (Q(3, 5), -1), (Q(-4, 5), 1)]:
        v = (2 - u**2) / u * sign
        d = (1 - u**2) / (2 * u**2)
        yield Data("PS", Matrix([u, v]), Matrix([(2 + u**2) / (4 * u), sign * u / 4]),
                   S.Zero, d, (1 - u**2) / u * sign, -d * sign, True)


def end(matrix, point, jf, ja):
    # Outward parameter w. The noncentral pole, if present, is at point.
    U = clean(w**2 * matrix)
    A = U.subs(w, 0)
    B = U.diff(w).subs(w, 0)
    u = factor_vector(A)
    k = next(i for i in range(3) if u[i])
    b = clean((B[:, k] - B[k, k] * u / (2 * u[k])) / u[k])
    eq(B, u * b.T + b * u.T)
    plus, minus = b + u / 2, b - u / 2
    eq(B, dyad(plus) - dyad(minus))
    v = factor_vector(residue(matrix, point)) if point else zeros(3, 1)
    analytic = clean(matrix - dyad(u) / w**2 - B / w - dyad(v) / (w - point))
    eq(analytic, diag(1, analytic[1, 1].subs(w, 0) - w, 0))
    if point < 0:
        eq(v[0], 0)

    metric = diag(1, 1, -1)
    # The self-adjoint central operator is nilpotent, including its sign.
    Z = diag(point, Matrix([[1, -1], [1, -1]]))
    G = Matrix.hstack(v, plus, minus)
    eq(Z.T * metric, metric * Z)
    eq((Z**2)[1:, 1:], zeros(2))
    eq(G * metric * (w * eye(3) - Z).inv() * G.T, matrix - analytic)
    a, z, x = [G[i, :].T for i in range(3)]

    def dot(a, b):
        return clean((a.T * metric * b)[0])

    eq(dot(a, a), -1)
    eq(dot(a, x), 0)
    eq(dot(x, x), 1)
    eq(dot(z, x), 0)
    eq(dot(a, z), jf)
    eq(dot(Z * a, x), ja)
    energy = dot(a, Z * a)
    eq(energy, point * v[0] ** 2 + u[0] ** 2)
    assert energy >= 0
    assert dot(Z * a, Z * a) <= max(0, point) * energy
    return a, z, x, Z, dot, energy


def test(data):
    F, G, _, _, D = products(data)
    j1, j2 = data.spin
    eq(data.om.dot(data.spin), 1)
    jump = clean(w * (D - eye(3)))
    eq(jump**2, zeros(3))
    eq(jump, -Matrix([1, -j1, -j2]) * Matrix([1, *data.om]).T)
    if data.ring:
        swap = C * exchange * C
        F, G = clean(exchange * G.subs(w, -w) * exchange), clean(swap * F.subs(w, -w) * swap)
        j1, j2 = j2, -j1
    eq(F * C * G * C, eye(3))
    X = data.d
    a, z, x, Z, dot, ell = end(F.subs(w, -w), X, j1, j2)
    b, zp, y, W, dot2, T = end(exchange * G * exchange, -X, j2, -j1)
    eq(ell + T, 1)
    if data.ring:
        K = -j1
        p, f = clean(a[0] / x[0]), clean(z[0] / x[0])
        r = clean(1 / x[0] ** 2)
        eq(r**2 * G[0, 0].subs(w, -X), 1)
        eq(y[0] ** 2, r)
        eq(zp[0], f * y[0])
        eq(X * (X * (1 / r**2 - 1) - 1), T)
        u, width = p**2 - 1 + r, r / (r + p**2)
        assert 0 <= u < r < 1 and p**2 <= 1 - X * (1 - r**2)
        assert K**2 <= (1 - r) * T**2
        L = Matrix([[-1, 0, p], [0, -1, f], [0, 0, w + X]])
        M = clean(L * F * L.T)
        eq(M.subs(w, -X), diag(r**2, 0, 0))
        eq(M.diff(w)[1:, 1:].subs(w, -X), diag(1 / r, -1 / r))
        # (X - Z) and (X + W) both have the outer pole removed.
        k = Matrix([0]).col_join((X * eye(2) - Z[1:, 1:]).inv() * (z - f * x)[1:, :])
        m = Matrix([0]).col_join((X * eye(2) + W[1:, 1:]).inv() * (f * y - zp - p * b)[1:, :])
        eq(dot(a, k), 0)
        eq(dot(x, k), 0)
        eq(dot(k, k), 1 / r - 1)
        eq(dot(Z * a, k), K)
        eq(dot2(b, m), -p)
        eq(dot2(m, m), -1 + r)
        eq(dot2(m - p * b, m - p * b), u)
        E = ell - X * p**2 / r
        assert K**2 <= (1 / r - 1) * width * E**2
        assert (1 - (1 / r - 1) * u) / (width * (1 / r - 1)) >= X / r
    print("Extremal", data.label, tuple(data.om), "time moments", ell, T, "PASS")


if __name__ == "__main__":
    for data in examples():
        test(data)
