#!/usr/bin/env python3
"""Blind exact-replay checks (Python standard library only).

(1) p_n defined by sum_n p_n(x) z^n = (1+z^2)^(-1/2) exp(x arctan z) are
    orthonormal under the law with MGF sec t. By cosine addition,
    E[G(X,z) G(X,w)] = sec(atan z + atan w) / sqrt((1+z^2)(1+w^2)) = 1/(1-zw).
(2) Base phi(y) + q phi(y-2M), log q = -(2b-2)M^2, x* = bM, v = M(y-x*).
    The base equals 2 phi(y) e^v cosh v. Each term of
    (sum_j w_j phi(y-theta_j))^2 / base * cosh v, theta_j = M((b+1)/2 + a_j),
    has exponent const + (a_i+a_j) v - v^2/(2M^2), exactly.
(3) Hellinger calibration 2 - 2 sqrt(1-eta) = eps^2, Hermite orthogonality from
    Gaussian moments, and finite-difference perturbations of the Gaussian.
Each claim has a deliberately wrong version that must be rejected.
Uses plain checks only, so it is safe under -E -B -O. Exits with status 1 on any failure.
"""
import math
import sys
from fractions import Fraction as F

FAILED = []


def check(name, ok, detail=""):
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, "  [%s]" % detail if detail else ""))
    if not ok:
        FAILED.append(name)


def reject(name, wrong_ok, detail=""):
    """Negative control: the deliberately wrong variant must fail."""
    check("rejects " + name, not wrong_ok, detail)


# ---------- exact truncated power series and moments (Fractions) ----------

def ser_mul(a, b, n):
    out = [F(0)] * (n + 1)
    for i in range(min(len(a), n + 1)):
        for j in range(min(len(b), n + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def ser_inv(a, n):
    out = [1 / F(a[0])] + [F(0)] * n
    for k in range(1, n + 1):
        s = sum((a[j] * out[k - j] for j in range(1, min(k, len(a) - 1) + 1)), F(0))
        out[k] = -s / a[0]
    return out


def cos_ser(n, s=1):  # cos(s t)
    return [F((-1) ** (k // 2) * s ** k, math.factorial(k)) if k % 2 == 0 else F(0)
            for k in range(n + 1)]


def gauss_ser(n, var=1):  # exp(var t^2 / 2)
    return [F(var ** (k // 2), 2 ** (k // 2) * math.factorial(k // 2)) if k % 2 == 0 else F(0)
            for k in range(n + 1)]


def moments(mgf):  # E X^k = k! [t^k] M(t)
    return [c * math.factorial(k) for k, c in enumerate(mgf)]


def gram(polys, mu):  # E[p q] for coefficient lists p, q
    return [[sum((p[i] * q[j] * mu[i + j] for i in range(len(p)) for j in range(len(q))), F(0))
             for q in polys] for p in polys]


def is_diag(G, norms):
    return all(G[i][j] == (norms[i] if i == j else 0)
               for i in range(len(G)) for j in range(len(G)))


# ---------- secant law ----------

def gen_binom(alpha, j):
    out = F(1)
    for i in range(j):
        out = out * (alpha - i) / (i + 1)
    return out


def gf_polys(N, power=F(-1, 2)):
    """Row n: x-coefficients of [z^n] (1+z^2)^power exp(x arctan z)."""
    pref = [gen_binom(power, k // 2) if k % 2 == 0 else F(0) for k in range(N + 1)]
    atan = [F((-1) ** (k // 2), k) if k % 2 else F(0) for k in range(N + 1)]
    rows = [[F(0)] * (N + 1) for _ in range(N + 1)]
    atan_k = [F(1)] + [F(0)] * N
    for k in range(N + 1):
        col = ser_mul(pref, atan_k, N)
        for n in range(N + 1):
            rows[n][k] = col[n] / math.factorial(k)
        atan_k = ser_mul(atan_k, atan, N)
    return rows


def secant_polynomials():
    print("-- (1+z^2)^(-1/2) exp(x arctan z) under the law with MGF sec t")
    N, D = 8, 16
    sec = ser_inv(cos_ser(D), D)
    sec2 = ser_mul(sec, sec, D)
    mu = moments(sec)
    euler = [1, 1, 5, 61, 1385, 50521, 2702765, 199360981, 19391512145]
    check("sec t moments are the secant (Euler) numbers",
          mu[0::2] == euler and not any(mu[1::2]))

    P = gf_polys(N)
    ok = P[0] == [1] + [0] * N and P[1] == [0, 1] + [0] * (N - 1)
    for n in range(1, N):
        xp = [F(0)] + P[n][:-1]
        ok = ok and all((n + 1) * P[n + 1][k] == xp[k] - n * P[n - 1][k] for k in range(N + 1))
    check("recurrence (n+1) p_{n+1} = x p_n - n p_{n-1}, from (1+z^2) G_z = (x-z) G", ok)

    ones = [1] * (N + 1)
    check("E[p_n p_m] = delta_nm exactly for n, m <= %d" % N, is_diag(gram(P, mu), ones))
    reject("wrong MGF sec^2 t", is_diag(gram(P, moments(sec2)), ones))
    reject("wrong scaling, MGF sec 2t", is_diag(gram(P, moments(ser_inv(cos_ser(D, 2), D))), ones))
    reject("wrong law, MGF exp(t^2/2)", is_diag(gram(P, moments(gauss_ser(D))), ones))
    P1 = gf_polys(N, F(-1))
    reject("wrong prefactor (1+z^2)^(-1) under sec t", is_diag(gram(P1, mu), ones))
    check("same mechanism: (1+z^2)^(-1) under sec^2 t gives norms n+1",
          is_diag(gram(P1, moments(sec2)), [n + 1 for n in range(N + 1)]))

# ---------- Gaussian translates over the two-point base ----------

def crossing_exponents():
    print("-- Gaussian translates over the base phi(y) + q phi(y-2M)")
    b, M = F(3, 2), F(2)
    a = [F(-1, 4), F(0), F(1, 4), F(1, 2)]
    logq = -(2 * b - 2) * M * M

    def lphi(theta):  # exponent -(y-theta)^2/2 of phi(y-theta), as [c0, c1, c2] in y
        return [-theta * theta / 2, theta, F(-1, 2)]

    def in_v(p):  # substitute y = x* + v/M = bM + v/M
        return [p[0] + p[1] * b * M + p[2] * (b * M) ** 2, p[1] / M + 2 * p[2] * b, p[2] / M ** 2]

    def lin(*terms):  # linear combination of exponent polynomials
        return [sum(s * p[k] for s, p in terms) for k in range(3)]

    def gap(lq):  # log[q phi(y-2M) / phi(y)] as a polynomial in v
        g = in_v(lin((1, lphi(2 * M)), (-1, lphi(F(0)))))
        return [g[0] + lq, g[1], g[2]]

    check("log[q phi(y-2M)/phi(y)] = 2v exactly, so base = 2 phi(y) e^v cosh v",
          gap(logq) == [0, 2, 0])
    reject("wrong log q = -(2b-1)M^2", gap(-(2 * b - 1) * M * M) == [0, 2, 0])

    def exps(center):  # exponent of phi(y-th_i) phi(y-th_j) / (2 phi(y) e^v), in v
        th = [M * (center + x) for x in a]
        out = {}
        for i in range(len(a)):
            for j in range(len(a)):
                R = in_v(lin((1, lphi(th[i])), (1, lphi(th[j])), (-1, lphi(F(0)))))
                out[i, j] = [R[0], R[1] - 1, R[2]]
        return out

    ex = exps((b + 1) / 2)
    d = [(b - 1) / 2 - x for x in a]
    check("v^2 coefficient is -1/(2M^2) for every pair",
          all(R[2] == -1 / (2 * M * M) for R in ex.values()))
    check("after removing constant and -v^2/(2M^2), exponent is exactly (a_i + a_j) v",
          all([0, R[1], R[2] + 1 / (2 * M * M)] == [0, a[i] + a[j], 0] for (i, j), R in ex.items()))
    check("constant is M^2 (b^2 - d_i^2 - d_j^2)/2 with d = (b-1)/2 - a",
          all(R[0] == M * M * (b * b - d[i] ** 2 - d[j] ** 2) / 2 for (i, j), R in ex.items()))
    reject("wrong centre theta_j = M(b/2 + a_j)",
           all(R[1] == a[i] + a[j] for (i, j), R in exps(b / 2).items()))

# ---------- Hellinger calibration, Hermite, finite differences ----------

def hermite(N, phys=False):
    s = 2 if phys else 1  # He_{n+1} = y He_n - n He_{n-1};  H_{n+1} = 2y H_n - 2n H_{n-1}
    H = [[F(1)], [F(0), F(s)]]
    for n in range(1, N):
        nxt = [F(0)] + [s * c for c in H[n]]
        for k, c in enumerate(H[n - 1]):
            nxt[k] -= s * n * c
        H.append(nxt)
    return H


def gaussian_stencils():
    print("-- Hellinger calibration, Gaussian moments / Hermite, finite differences")
    Q = [F(1, 2), F(1, 3), F(1, 6), F(0)]

    def mix(eta):  # (1-eta) Q + eta * (point mass outside supp Q)
        return [(1 - eta) * q for q in Q[:-1]] + [eta]

    ok = True
    for eps in (F(1, 10), F(1, 2), F(1), F(6, 5), F(7, 5)):
        eta = eps ** 2 - eps ** 4 / 4
        r = 1 - eps ** 2 / 2  # claimed sqrt(1 - eta)
        P = mix(eta)
        ok = ok and (0 <= eta <= 1 and r >= 0 and r * r == 1 - eta and 2 - 2 * r == eps ** 2
                     and sum(P) == 1 and all(p * q == (r * q) ** 2 for p, q in zip(P, Q)))
    check("eta = eps^2 - eps^4/4 gives 2 - 2 sqrt(1-eta) = eps^2 exactly (sqrt(p q) = r q)", ok)
    eps = F(1, 2)
    reject("naive Hellinger calibration", 1-eps**2 == (1-eps**2/2)**2)

    N = 8
    fact = [math.factorial(n) for n in range(N + 1)]
    mu = moments(gauss_ser(2 * N))
    He = hermite(N)
    check("N(0,1) moments are (2k-1)!!",
          all(mu[k] == (math.prod(range(1, k, 2)) if k % 2 == 0 else 0) for k in range(2 * N + 1)))
    check("E[He_n He_m] = n! delta_nm exactly", is_diag(gram(He, mu), fact))
    reject("moments of N(0,2)", is_diag(gram(He, moments(gauss_ser(2 * N, 2))), fact))
    reject("physicists' H_n under N(0,1)",
           is_diag(gram(hermite(N, True), mu), [2 ** n * fact[n] for n in range(N + 1)]))
    ok = True
    for n in range(N + 1):  # [theta^n] exp(theta y) exp(-theta^2/2)
        c = [F(0)] * (n + 1)
        for j in range(n // 2 + 1):
            c[n - 2 * j] += F(-1, 2) ** j / (fact[n - 2 * j] * fact[j])
        ok = ok and c == [x / fact[n] for x in He[n]]
    check("phi(y-theta)/phi(y) = exp(theta y - theta^2/2) = sum_n He_n(y) theta^n / n!", ok)

    n, R = 3, 30
    w = [(-1) ** (n - k) * math.comb(n, k) for k in range(n + 1)]
    S = [[0] * (R + 1) for _ in range(R + 1)]  # Stirling numbers of the second kind
    S[0][0] = 1
    for r in range(1, R + 1):
        for k in range(1, r + 1):
            S[r][k] = k * S[r - 1][k] + S[r - 1][k - 1]
    mom = [sum(wk * k ** r for k, wk in enumerate(w)) for r in range(R + 1)]
    check("difference weights: sum_k w_k k^r = n! S(r,n), zero for r < n",
          all(mom[r] == fact[n] * S[r][n] for r in range(R + 1)))
    coef = [F(m * m, math.factorial(r)) for r, m in enumerate(mom)]
    check("chi^2 = sum_kl w_k w_l e^{kl h^2} = n! h^(2n) + O(h^(2n+2)) (exact coefficients)",
          not any(coef[:n]) and coef[n] == fact[n])


def main():
    secant_polynomials()
    crossing_exponents()
    gaussian_stencils()
    if FAILED:
        print("%d check(s) FAILED: %s" % (len(FAILED), "; ".join(FAILED)))
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
