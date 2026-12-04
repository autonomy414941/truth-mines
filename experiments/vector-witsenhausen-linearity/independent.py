#!/usr/bin/env python3
"""Exact Fraction cross-check: 2-D Witsenhausen problem with X ~ N(0, Sigma), Z ~ N(0, I), Y = U + Z,
cost = k^2 E|U - X|^2 + E|U - decoder(Y)|^2. Linear encoders U = A X, so U and Y are Gaussian.
Claim checked: cost(Gaussian reference decoder) - cost(optimal decoder) = E_p|s_p - s_g|^2,
the relative Fisher information of law(Y) with respect to the reference Gaussian N(0, Q)."""
from fractions import Fraction as F


def check(ok, what):  # unlike assert, this still runs under python -O
    if not ok:
        raise AssertionError(what)
    print("ok  ", what)


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def add(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(2)] for i in range(2)]


def T(A):
    return [[A[j][i] for j in range(2)] for i in range(2)]


def tr(A):
    return A[0][0] + A[1][1]


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def inv(A):
    d = det(A)
    return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]


def diag(a, b):
    return [[F(a), F(0)], [F(0), F(b)]]


def quad(M, S):
    return tr(mul(mul(M, S), T(M)))  # E|M V|^2 when Cov V = S



I, ZERO = diag(1, 1), diag(0, 0)
r = F(3, 5)
k2 = (1 + r) ** 2 * r * (2 - r)
v = [r ** 2 / (1 - r ** 2), F(1, 4)]               # reference output variances
beta = [x / (1 + x) for x in v]                    # reference decoder gains, D = diag(beta)
gain = [k2 / (k2 + (1 - b) ** 2) for b in beta]    # best linear encoder reply to D
Sigma = diag(*[x / g ** 2 for x, g in zip(v, gain)])  # stationarity: Var(gain_i X_i) = v_i
Q = add(I, diag(*v))                               # reference Gaussian law of Y
Qi, D = inv(Q), diag(*beta)
check(D == add(I, Qi, -1), "reference decoder y -> D y equals y + Gaussian score s_g(y)")


def costs(A):
    P = mul(mul(A, Sigma), T(A))                   # Cov U
    C = add(I, P)                                  # Cov Y
    enc = k2 * quad(add(A, I, -1), Sigma)
    ref = quad(add(I, D, -1), P) + quad(D, I)      # U - D Y = (I - D) U - D Z
    opt = tr(add(P, mul(mul(P, inv(C)), P), -1))   # Gaussian conditional covariance
    check(opt == 2 - tr(inv(C)), "optimal MMSE = n - J(Y)")
    M = add(Qi, inv(C), -1)                        # s_p(y) - s_g(y) = M y
    return enc + ref, enc + opt, quad(M, C), quad(M, Q)


A0 = diag(*gain)
check(mul(mul(A0, Sigma), T(A0)) == diag(*v), "stationary diagonal encoder gives output variances v")
check(add([[k2 * x for x in row] for row in add(A0, I, -1)], mul(mul(Qi, Qi), A0)) == ZERO,
      "gradient of the reference-decoder cost vanishes at A0")
c_ref, c_opt, J, _ = costs(A0)
check(c_ref == c_opt and J == 0, "at A0 the two decoders agree and the relative Fisher info is 0")

for name, A in [("mixing", [[F(4, 5), F(1, 3)], [F(-1, 4), F(3, 4)]]),
                ("rank-deficient", [[F(1, 2), F(1, 3)], [F(3, 2), F(1)]])]:
    c_ref, c_opt, J, J_swapped = costs(A)
    print(f"{name}: det={det(A)} ref={c_ref} opt={c_opt} J={J}")
    check((det(A) == 0) == (name == "rank-deficient"), f"{name}: expected rank")
    check(c_ref - c_opt == J and J > 0, f"{name}: cost drop equals relative Fisher info")
    check(J_swapped != J, f"{name}: negative control, expectation under the reference law fails")

# Gaussian interpolation of channel 1: W = U1 + sqrt(t) Z', Y1 = W + sqrt(1 - t) Z''.
# Gaussian Fisher info is 1/Var, so f(t) = J(U1)/J(W) + J(W)/J(Y1) = (v+t)/v + (1+v)/(v+t).
def f(t, x):
    return (x + t) / x + (1 + x) / (x + t)


def df(t, x):
    return 1 / x - (1 + x) / (x + t) ** 2



t_star = r / (1 + r)
check(df(t_star, v[0]) == 0 and (v[0] + t_star) ** 2 == v[0] * (1 + v[0]),
      "t = r/(1+r) is stationary: Var W is the geometric mean of Var U1 and Var Y1")
check(2 * (1 + v[0]) / (v[0] + t_star) ** 3 > 0, "f'' > 0, so t* is the minimum")
eps = F(1, 100)
check(f(t_star - eps, v[0]) > f(t_star, v[0]) < f(t_star + eps, v[0]), "nearby t cost more")
check(df(t_star, v[1]) != 0, "negative control: t* is not stationary for channel 2 (v = 1/4)")
print("all checks passed")
