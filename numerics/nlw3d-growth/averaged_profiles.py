"""High-frequency one-phase limit of the profiles with weight C (1-x)^{-e}, p = 7: smooth averaged flows exist only for discrete kap.
u = -x k/w (k = wave number in x). With one phase <F_x^2> x^2 = u^2 q, <F_x F_tau> x = -u q, <F_tau^2> = q (w = 1) and q^3 = const u (1-u)/(x g):
    u' [1 - (1-2u)^2/(6u(1-u))] = (1-kap) u/x - (1-2u)/6 (1/x + e/(1-x)).
Sonic where u (1-u) = 1/10, regular centre u(1) = 1/2. The sonic point is a node with exponent ratio N(kap): general flows differ from the analytic one by
C(kap) t^N, t = x/x_s - 1. The regular flow from the centre is integrated outwards and compared with the analytic flow. Zeros of C are smooth profiles; C has
poles where N is an integer (resonance).
averaged_profiles.py [e]"""
import sys, warnings
import numpy as np
from numpy.polynomial import polynomial as P

warnings.filterwarnings("ignore")
e = float(sys.argv[1]) if len(sys.argv) > 1 else 6.
us = (1 - np.sqrt(.6)) / 2
num = lambda x, u, k: (1 - k) * u / x - (1 - 2 * u) / 6 * (1 / x + e / (1 - x))
den = lambda u: 1 - (1 - 2 * u)**2 / (6 * u * (1 - u))


def sonic(k):
    ga = 6 * (1 - k) * us / (1 - 2 * us) - 1
    return ga / (e + ga)


def slopes(k):  # den = b (u-us), num = nx (x-xs) + nu (u-us): b s^2 - nu s - nx = 0
    xs, h = sonic(k), 1e-6
    b = (den(us + h) - den(us - h)) / (2 * h)
    nu = (num(xs, us + h, k) - num(xs, us - h, k)) / (2 * h)
    nx = (num(xs + h * xs, us, k) - num(xs - h * xs, us, k)) / (2 * h * xs)
    D = nu * nu + 4 * b * nx
    return xs, b, nu, nx, D


def series(k, s0, xs, n=14):
    """Taylor coefficients in t = (x-xs)/xs of the analytic solution with slope s0"""
    c = np.zeros(n + 1)
    c[0], c[1] = us, s0 * xs
    # u' * D(u) * 6u(1-u) x (1-x) = [...] polynomial identity
    X = np.array([1., 1.])  # x/xs; u' = (du/dt)/xs
    X1 = np.array([1 - xs, -xs])

    def res(c):
        u, du = c, P.polyder(c)
        u1 = P.polysub([1.], u)
        w = P.polysub([1.], 2 * u)
        a = 6 * P.polymul(u, u1)
        L = P.polymul(P.polymul(du, P.polysub(a, P.polymul(w, w))), P.polymul(X, X1))
        B = P.polysub((1 - k) * P.polymul(u, X1), P.polymul(w, P.polyadd(X1, e * xs * X)) / 6)
        return P.polysub(L, P.polymul(a, B))
    for m in range(2, n + 1):
        r0 = res(c)
        r0 = r0[m] if len(r0) > m else 0.
        c[m] = 1.
        r1 = res(c)[m]
        c[m] = 0.
        c[m] = -r0 / (r1 - r0)
    return c


ratio = lambda k: (lambda q: (q[2] + np.sqrt(q[4])) / (q[2] - np.sqrt(q[4])))(slopes(k))


def constant(ks, n, t):
    """C(kap), with the comparison made at x = x_s (1+t)"""
    ks = np.atleast_1d(ks)
    s0 = 1e-4
    c = (1 - ks) / 2 / (1 + e / 3)
    u = .5 - c * s0
    X = lambda a: 1 / (1 + np.exp(-a))
    f = lambda a, u: num(X(a), u, ks) / den(u) * X(a) * (1 - X(a))
    xs = np.array([slopes(k)[0] for k in ks])
    a = np.full(len(ks), np.log((1 - s0) / s0))
    h = (np.log(xs * (1 + t) / (1 - xs * (1 + t))) - a) / n
    for _ in range(n):
        k1 = f(a, u)
        k2 = f(a + h / 2, u + h / 2 * k1)
        k3 = f(a + h / 2, u + h / 2 * k2)
        k4 = f(a + h, u + h * k3)
        u = u + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        a = a + h
    out = []
    for k, v in zip(ks, u):
        x, b, nu, nx, D = slopes(k)
        out.append((v - np.polyval(series(k, (nu - np.sqrt(D)) / (2 * b), x, 26)[::-1], t)) / t**ratio(k))
    return np.array(out)


if __name__ == "__main__":
    print("e = %g: a sonic point needs kap < %.5f" % (e, 1 - (1 - 2 * us) / (6 * us)))
    for k in (-.15, -.2, -.3, -.5, -.9, -1.5, -2.):
        xs, b, nu, nx, D = slopes(k)
        print("  kap = %5.2f: sonic at x = %.4f, %s, N = %.2f" % (k, xs, "node" if D > 0 > b * nx else "saddle or focus", ratio(k)))
    ks = np.concatenate([np.linspace(-1., -.6, 41), np.linspace(-.598, -.33, 135)])
    C, N = constant(ks, 6000, .1), np.array([ratio(k) for k in ks])
    print("smooth profiles (zeros of C between two resonances):")
    for i in range(1, len(ks) - 2):
        w = C[i - 1:i + 3]
        if np.isfinite(w).all() and w[1] * w[2] < 0 and np.all(np.diff(w) > 0) and abs(N[i] - round(N[i])) > .15:
            z = ks[i] - w[1] * (ks[i + 1] - ks[i]) / (w[2] - w[1])
            print("  kap = %.4f, N = %.3f" % (z, ratio(z)))
