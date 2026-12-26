"""Exact scalar, jet and projection tests, independent of the Lean proofs."""

from random import Random

from sympy import (
    Matrix,
    diag,
    eye,
    limit,
    oo,
    sqrt,
    symbols,
)
from sympy import Rational as Q
from transfer import C, dyad, eq, w


def mazur():
    x, y, z, u, v = symbols("x y z u v")
    dx, dy, dz, du, dv = symbols("dx dy dz du dv")
    t = symbols("t")
    chi = Matrix([u, v])
    H = Matrix([[x, y], [y, z]])
    f = H.det()
    phi = diag(0, H) + dyad(Matrix([1, -u, -v])) / f
    inv = diag(f, 0, 0)
    J = chi.T.col_join(eye(2))
    inv += J * H.inv() * J.T
    eq(phi * inv, eye(3))
    eq(phi.det(), 1)
    ds = {a: a + t * b for a, b in zip((x, y, z, u, v), (dx, dy, dz, du, dv))}
    dphi = phi.subs(ds).diff(t).subs(t, 0)
    source = f * (dphi * inv * dphi)[0, 0] - (f * dphi[0, 0]) ** 2
    eq(source, (Matrix([[du, dv]]) * H.inv() * Matrix([du, dv]))[0] / f)
    print("Logarithmic Mazur projection PASS")


def junctions():
    r, n, b = symbols("r n b", real=True)
    a = Matrix([[0, 1], [1, n]])
    angular = a.inv().T * Matrix([[-1 / r, b], [b, 1 / r]]) * a.inv()
    eq(angular.det() + 1 / r**2, -(b**2))
    eq(angular.subs(b, 0).inv(), a * diag(-r, r) * a.T)
    p, f, j1, j2, c, l, d, m, a0 = symbols("p f j1 j2 c l d m a0")
    X = Matrix([[-1, 0, p], [0, -1, f], [0, 0, w - l]])
    G = Matrix(
        [
            [1 - 1 / w + m / w**2, -j1 / w**2, j2 / w],
            [-j1 / w**2, 1 / w + d / w**2, c / w**2],
            [j2 / w, c / w**2, -w + a0],
        ]
    )
    W = X.inv().T * C * G * C * X.inv()
    moment = (w * (W - diag(1, 0, 0))).applyfunc(lambda u: limit(u, w, oo))
    eq(moment, Matrix([[-1, 0, -p], [0, 1, 0], [-p, 0, -1]]))
    # Transformed 0,2 residue and the coefficient of the cubic pole.
    beta, eta, z, _R = symbols("beta eta z R")
    factor0 = X.inv().T * C * Matrix([beta, eta, z])
    eq(factor0, Matrix([beta, -eta, (f * eta - z - p * beta) / (w - l)]))
    eq((w - l) ** 2 * factor0[2].subs(beta, 0) ** 2, (z - f * eta) ** 2)
    # Det sign and period are both necessary for the two slopes to decouple.
    assert angular.subs({r: Q(1, 3), b: 1, n: 0}).det() != -9
    print("Corner jets, end signs and inverse moments PASS")


def spin_floor():
    s, q, B, d, _H, _u, r = symbols("s q B d H u r")
    V = q**2 - 1 + s
    T = q**2 * B + d
    C0 = T + s * B
    excess = V * B**2 + (q * C0 - B) ** 2 - V * T * C0
    eq(
        excess,
        (q**2 + s) * (q - 1) ** 2 * B**2
        + (1 - s) * d**2
        + ((1 - s) * (q**2 - 1) - s**2 + (q - 1) ** 2) * B * d,
    )
    eq((2 - r) ** 2 - (1 - r) * (3 - r), 1)
    eq(Q(3, 4) ** 3 + Q(3, 4) ** 2, Q(63, 64))
    assert Q(5, 16) + 2 * sqrt(Q(2, 5) * Q(5, 16)) > 1
    print("Strict spin excess and terminal constants PASS")


def transverse():
    W, a, N, E, t, K, k, loss = symbols("W a N E t K k loss")
    H = t + W * E
    cov = H * k - W * a * K
    gram = H**2 - 2 * H * W * a**2 * t + W**2 * a**2 * (t * E - loss) + W * (t * a) ** 2
    eq(gram, H**2 - W * t * H * a**2 - W**2 * a**2 * loss)
    slack = N * (H**2 - W * t * H * a**2) - cov**2
    eq(
        N * H**2 * (W * K**2 - (k**2 - N) * t * H),
        (N * t * H + W * K**2) * slack + W * (K * cov - N * t * H * a) ** 2,
    )
    # Exercise signed Gram systems in which all positive coordinates occur.
    # Include both equality and strict inequality at the last coordinate.
    rng = Random(32761)
    wrong = False
    equalities = 0
    for size in range(1, 10):
        for _ in range(12):
            a = Matrix([Q(rng.randint(-9, 9), 5) for _ in range(size)])
            k = Matrix([Q(rng.randint(-8, 8), 7) for _ in range(size)])
            t = Q(size, 3)
            W = Q(rng.randint(1, 9), 11)
            X = diag(*(Q(j + 1, 3) for j in range(size)))
            E, K = a.dot(X * a), k.dot(X * a)
            N = k.dot(k) - W * a.dot(k) ** 2 / (1 + W * a.dot(a))
            H = t + W * E
            q = k[-1] ** 2
            assert K**2 <= N * E * H
            assert q * t <= N * H
            assert (q - N) * t * H <= W * K**2
            equalities += int((q - N) * t * H == W * K**2)
            wrong |= (q - N) * t * H > W * K**2 / 2
    assert equalities >= 12 and wrong
    print("Transverse projection identity, 108 rational trials and false strengthening PASS")


if __name__ == "__main__":
    mazur()
    junctions()
    spin_floor()
    transverse()
