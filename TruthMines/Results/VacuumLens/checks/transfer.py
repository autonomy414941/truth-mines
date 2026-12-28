"""Exact LT products. All w coordinates are twice the canonical z coordinates."""

from dataclasses import dataclass

from sympy import (
    Matrix,
    MatrixBase,
    S,
    Symbol,
    cancel,
    diag,
    eye,
    factor,
    sqrt,
    zeros,
)
from sympy import Rational as Q

w = Symbol("w")
C = diag(-1, 1, -1)
exchange = Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])


def clean(a):
    if isinstance(a, MatrixBase):
        return a.applyfunc(clean)
    return factor(cancel(a))


def eq(a, b):
    diff = clean(a - b)
    assert diff == (zeros(*a.shape) if isinstance(a, MatrixBase) else 0), diff


def residue(mat, t):
    return clean((w - t) * mat).subs(w, t).applyfunc(clean)


def dyad(col):
    return col * col.T


def factor_vector(mat):
    """Extract a real residue factor after taking out its specified sign."""
    assert mat.rank() == 1 and mat == mat.T
    k = next(i for i in range(mat.rows) if mat[i, i] != 0)
    assert mat[k, k] > 0
    v = clean(mat[:, k] / sqrt(mat[k, k]))
    eq(mat, dyad(v))
    return v


def X(frame, x, y, t):
    return frame * Matrix([[-1, 0, x], [0, -1, y], [0, 0, w - t]]) * frame.inv()


@dataclass(frozen=True)
class Data:
    label: str
    om: Matrix
    spin: Matrix
    h: object
    d: object
    p: object
    q: object
    ring: bool


def mp(u, v):
    """Myers–Perry, LT (243)."""
    a = u * (1 - v**2) / (1 - u**2 * v**2)
    b = v * (1 - u**2) / (1 - u**2 * v**2)
    return Data(
        "MP",
        Matrix([u, v]),
        Matrix([a, b]),
        clean(1 - u * a - v * b),
        S.Zero,
        S.Zero,
        S.Zero,
        False,
    )


def ps(u, k, sign=1):
    """Balanced Pomeransky–Sen'kov, LT (262), (266)–(270)."""
    f = k - 1 + u**2
    g = k - 2 + 2 * u**2
    v = sign * sqrt(k**2 * (u**4 - (k - 2) * (1 - u**2)) / (u**2 * f * g))
    assert v.is_real and 0 < 1 - u**2 < k - 1 <= (1 - u**2) + 1 / (1 - u**2) - 1
    a = (1 + (g + 1) * f) / (u * (k + u**2) ** 2)
    b = clean(v * f * g / (k * (k + u**2) ** 2))
    d = (1 - u**2) / (u**2 * (k + u**2))
    h = clean(1 - u * a - v * b)
    eq(h, d * (k - 2 + u**2))
    return Data(
        "PS", Matrix([u, v]), Matrix([a, b]), h, d, v * (1 - u**2) / k, -v * u * d / k, True
    )


def products(data):
    """Start from endpoint matrices (98), (100) and products (105)–(119)."""
    a, b = data.spin
    u, v = data.om
    h, d, p, q = data.h, data.d, data.p, data.q
    assert h >= 0 and (not data.ring or d > 0)
    W = Matrix([[-u, -v, 1], [1, 0, 0], [0, 1, 0]])
    left = X(eye(3), v - p, -v * a - q, 0)
    h0, h1 = X(W, 0, 0, 0), X(W, a, b, h)
    right = X(exchange, -u, u * b, h + d)
    path = [(left, h0)]
    if data.ring:
        path += [(h1, X(eye(3), 0, 0, h)), (X(eye(3), p, q, h + d), right)]
    else:
        path += [(h1, right)]
    T, B = eye(3), eye(3)
    for U, V in path:
        T = clean(T * U.inv() * V)
        B = clean(V.inv() * U * B)
    F, G = clean(-T * C), clean(-B * C)
    eq(F, F.T)
    eq(G, G.T)
    eq(F * C * G * C, eye(3))
    eq(F.det(), -1)
    U = clean(left.inv().T * C * G * C * left.inv())
    D = clean(h1 * h0.inv())
    Dinv = clean(h0 * h1.inv())
    V = clean(Dinv.T * U * Dinv)
    return F, G, U, V, D


def controls():
    yield mp(S.Zero, S.Zero)
    yield mp(Q(1, 2), Q(-1, 3))
    yield mp(Q(-4, 5), Q(5, 6))
    u = Q(3, 5)
    yield ps(u, 2 + u**4 / (1 - u**2))
    yield ps(Q(3, 4), S(2))
    yield ps(Q(-4, 5), S(2), -1)


if __name__ == "__main__":
    for example in controls():
        products(example)
        print(example.label, tuple(example.om), "h =", example.h, "PASS")
