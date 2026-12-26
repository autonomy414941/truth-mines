"""Exact physical controls for the pole system and the horizon estimate."""

from sympy import Matrix, S, diag, eye, sqrt, zeros
from transfer import (
    C,
    clean,
    controls,
    dyad,
    eq,
    exchange,
    factor_vector,
    products,
    residue,
    w,
)


def horizon(data, U, V, D):
    h, om, J = data.h, data.om, data.spin
    r = [h, h + data.d] if data.ring else [h]
    e = Matrix([1, 0, 0])
    ell = Matrix([1, *om])
    g = Matrix([1, *(-J)])
    Z = (-om.T).col_join(eye(2))
    v = Matrix([0, 1])
    u = v if data.ring else Matrix([1, 0])
    det = abs(Matrix.hstack(v, u).det())
    eq(h + (J.T * om)[0], 1)
    eq(D, eye(3) - g * ell.T / w)
    eq(U, D.T * V * D)
    eq(D * Z, Z)
    H = clean(-Z.T * U * Z)
    eq(H, -Z.T * V * Z)

    delta = -residue(U, 0)[0, 0]
    gamma = residue(V, h)[0, 0]
    A = residue(H, 0)[1, 1]
    B = -residue(H, h)[int(data.ring), int(data.ring)]
    assert all(j > 0 for j in (delta, gamma, A, B))
    k2 = clean(A / delta)
    eq(k2 * gamma, B)
    T = clean(A * gamma)
    eq(T, B * delta)
    L = sqrt(A) * v
    alpha = clean((J.T * L)[0] / h)
    P = {i: factor_vector(-residue(H, i)) for i in r}
    beta = {i: clean((J.T * P[i])[0] / i) for i in r}
    eq(dyad(P[h]), B * dyad(u))

    # Reassemble every entry from the predicted signed partial fractions.
    u0 = dyad(e) - (delta * dyad(ell) + diag(0, dyad(L))) / w
    v0 = dyad(e) + (gamma * dyad(ell) + diag(0, B * dyad(u))) / (w - h)
    v0 -= dyad(Matrix([0, *L]) + alpha * ell) / w
    for i in r:
        u0 += dyad(Matrix([0, *P[i]]) + beta[i] * ell) / (w - i)
        if i != h:
            v0 += diag(0, dyad(P[i])) / (w - i)
    eq(U, u0)
    eq(V, v0)

    lm = alpha * L
    rm = sum((beta[i] * P[i] for i in r), zeros(2, 1))
    eq(gamma, 1 + alpha**2)
    eq(delta, 1 + sum(s**2 for s in beta.values()))
    eq(om, lm + rm)
    eq(h * alpha**2 + sum(i * beta[i] ** 2 for i in r), 1 - h)
    Kl = dyad(L) + dyad(lm)
    Kr = sum((dyad(P[i]) for i in r), zeros(2)) + dyad(rm)
    eq(Kr - Kl, diag(1, -1))
    eq(Kl, T * dyad(v))
    z = Matrix([-1, 0])
    polar = clean((z.T * H * z)[0]).subs(w, 0)
    s = clean(sum(P[i][0] ** 2 / i for i in r))
    eq(polar, 1 / (k2 * delta**2))
    eq(polar, s - om[0] ** 2)
    assert om[0] ** 2 <= s * (1 - h * gamma)
    assert polar >= h * gamma * s >= gamma * B * det**2
    assert T >= 1 and det * T <= 1 and det in (0, 1)
    if data.ring:
        assert T > 1 and det == 0
    else:
        eq(T, 1)
    return det, T, gamma, delta


def infinity(F, G, spin, pts, h):
    J, K = spin[1], -spin[0]
    eq(F * C * G * C, eye(3))
    eq(F.det(), -1)
    eq(F, F.T)
    eq(G, G.T)
    # F and G at the two asymptotic ends in the fixed frame.
    a, z, xi, b, eta, zp = ({} for _ in range(6))
    for i in pts:
        a[i], z[i], xi[i] = factor_vector((1 if i == h else -1) * residue(F, i))
        b[i], eta[i], zp[i] = factor_vector((-1 if i == 0 else 1) * residue(G, i))
        if i < 0:
            eq(b[i], 0)
            r2 = 1 / clean(G[0, 0]).subs(w, i)
            eq(eta[i] ** 2, r2 * xi[i] ** 2)
        if i > h:
            eq(a[i], 0)
            s2 = 1 / clean(F[0, 0]).subs(w, i)
            eq(xi[i] ** 2, s2 * eta[i] ** 2)

    def neg(i):
        return -1 if i == h else 1

    def alt(i):
        return -1 if i == 0 else 1

    def dot(u, v):
        return clean(sum(neg(i) * u[i] * v[i] for i in pts))

    def dot2(u, v):
        return clean(sum(alt(i) * u[i] * v[i] for i in pts))

    for mul, al, x, y in [(dot, a, xi, z), (dot2, b, eta, zp)]:
        eq(mul(al, al), -1)
        eq(mul(x, x), 1)
        eq(mul(al, x), 0)
        eq(mul(x, y), 0)
    X = {i: h - i for i in pts if i <= 0}
    Y = {i: i for i in pts if i >= h}
    ell = clean(sum(X[i] * a[i] ** 2 for i in X))
    T = clean(sum(Y[i] * b[i] ** 2 for i in Y))
    eq(ell + T, 1 - h)
    eq(-dot(z, a), K)
    eq(sum(Y[i] * b[i] * eta[i] for i in Y), K)
    eq(sum(X[i] * a[i] * xi[i] for i in X), J)
    eq(dot2(zp, b), J)
    for i in pts:
        if i < 0:
            eq(
                -i * (clean(G[0, 0]).subs(w, i) - 1),
                1 + sum(Y[j] * b[j] ** 2 / (j - i) for j in Y),
            )
        if i > h:
            eq(
                (i - h) * (clean(F[0, 0]).subs(w, i) - 1),
                1 + sum(X[j] * a[j] ** 2 / (i - j) for j in X),
            )
    return a, z, xi, b, eta, zp, dot, dot2, ell, T


def reflected(data, F, G):
    """Interchange the ends and use the signs fixed by C."""
    h, L = data.h, -data.d
    assert L < 0
    Z = exchange
    Y = C * exchange * C
    FF = clean(Z * G.subs(w, h - w) * Z)
    GG = clean(Y * F.subs(w, h - w) * Y)
    spin = Matrix([data.spin[1], -data.spin[0]])
    pts = [L, 0, h]
    a, z, xi, b, eta, zp, dot, _, ell, T = infinity(FF, GG, spin, pts, h)
    K = -spin[0]
    r = clean(1 / xi[L] ** 2)
    p, f = clean(a[L] / xi[L]), clean(z[L] / xi[L])
    eq(r**2 * clean(GG[0, 0]).subs(w, L), 1)
    eq(eta[L] ** 2, r)
    eq(zp[L], f * eta[L])
    assert 0 < r < 1 and p**2 < 1
    X = Matrix([[-1, 0, p], [0, -1, f], [0, 0, w - L]])
    M = clean(X * FF * X.T)
    W = clean(X.inv().T * C * GG * C * X.inv())
    eq(M * W, eye(3))
    eq(M.subs(w, L), diag(r**2, 0, 0))
    eq(M.diff(w)[1:, 1:].subs(w, L), diag(1 / r, -1 / r))
    eq(residue(W, L), diag(0, r, -r))
    eq(r**2, 1 - (a[h] - p * xi[h]) ** 2 / (h - L) + (a[0] - p * xi[0]) ** 2 / (-L))
    assert p**2 <= 1 - (h - L) * (1 - r**2)
    k = {i: clean((z[i] - f * xi[i]) / (i - L)) if i != L else S.Zero for i in pts}
    eq(dot(k, a), 0)
    eq(dot(k, xi), 0)
    eq(dot(k, k), 1 / r - 1)
    eq(h * a[0] * k[0], K)
    t = {i: clean((f * eta[i] - zp[i] - p * b[i]) / (i - L)) for i in [0, h]}
    eq(b[h] * t[h] - b[0] * t[0], -p)
    eq(t[h] ** 2 - t[0] ** 2, -1 + r)
    E, N, width = clean(h * a[0] ** 2), 1 / r - 1, r / (r + p**2)
    eq(ell, (h - L) * p**2 / r + E)
    assert K**2 <= N * E * (h + width * E)
    # Entirely local/ADM observable form. This is the same quantity
    # evaluated for the charged solution in armas_charges.py.
    inferred = clean((h - L) * ((-L) * (1 / r**2 - 1) - 1))
    eq(inferred, T)
    u = p**2 - 1 + r
    d = (h - L) / r
    theta = d * (1 - r**2)
    c = (1 - N * u) / (width * N)
    assert 0 <= u < r and u / r <= 1 - theta
    assert c >= d and T + h <= d
    assert K**2 <= (1 - r) * inferred * (inferred + h) <= d * T
    print("  disc-side spin check", clean(K**2), "<=", clean((1 - r) * T * (T + h)))
    # A wrong angular sign after reflection must be detected with both spins.
    if data.spin[1] != 0:
        wrong = Z * F.subs(w, h - w) * Z
        assert clean(FF * C * wrong * C - eye(3)) != zeros(3)


def unbalanced():
    """Two outer corners with two finite axes. Unit periods must fail."""
    left, right = -S(2) / 3, S(3) / 2
    h = S.One
    Z = (w - left) * (w - right)
    F = diag(w / (w - h), Z / w, -(w - h) / Z)
    G = clean(F.inv())
    pts = [left, S.Zero, h, right]
    _, _, xi, _, eta, _, _, _, ell, T = infinity(F, G, zeros(2, 1), pts, h)
    eq(ell, 0)
    eq(T, 0)
    r = sqrt(1 / G[0, 0].subs(w, left))
    s = sqrt(1 / F[0, 0].subs(w, right))
    assert xi[left] ** 2 < 1 / r and eta[right] ** 2 < 1 / s
    print("Two-sided static test rejected by the two independent outer periods")


if __name__ == "__main__":
    for data in controls():
        F, G, U, V, D = products(data)
        pts = [0, data.h] + ([data.h + data.d] if data.ring else [])
        answer = horizon(data, U, V, D)
        infinity(F, G, data.spin, pts, data.h)
        if data.ring:
            reflected(data, F, G)
        print(data.label, tuple(data.om), "(p, T, gamma, delta) =", answer, "PASS")
    unbalanced()
