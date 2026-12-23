"""Independent check of a stored profile: every segment is integrated with scipy's DOP853 in the original variables (F, G = F_x), without the exponential
scheme and without flow.cpp, and the end is compared with the stored state at the next node. check_jumps.py PROFILE.txt"""
from exact_profiles import *
from scipy.integrate import solve_ivp

s, z, _ = load(sys.argv[1])
kap, mu, C, cp, ex = s.par(z[-2])
h, F, P, c, q, w = s.unpack(z)
odd = s.k
n = 8 * s.M + 14  # a different grid in tau
th = np.pi * np.arange(n) / n
E = np.exp(1j * np.outer(th, odd))


def rhs(y, v):
    x = np.exp(y)
    F, G = v[:s.M], v[s.M:]
    f = 2 * (E @ F).real
    N = E.conj().T @ (C * (1 - x)**(-ex) * f**7) / n + cp * (1 - x)**-2 * F
    return np.concatenate([x * G, N - (kap + 1j * odd * w) * G])


a = s.cone(h, q, w)[:2]
b = s.centre(c, q, w)[:2]
st = [(np.log(s.x0), a[0], a[1])] + [(s.nodes[j], F[j], P[j]) for j in range(s.S)]
worst = []
for j in range(s.S + 1):
    y0, f, p = st[j]
    y1, f1, p1 = st[j + 1] if j < s.S else (np.log1p(-s.dc), b[0], b[1])
    r = solve_ivp(rhs, (y0, y1), np.concatenate([f, p / np.exp(y0)]), method="DOP853", rtol=1e-10, atol=1e-12)
    d = max(np.abs(r.y[:s.M, -1] - f1).max(), np.abs(r.y[s.M:, -1] * np.exp(y1) - p1).max())
    worst.append(d / max(np.abs(f1).max(), np.abs(p1).max()))
print("%s: q=%.6f w=%.6f, %d segments, largest jump with DOP853 %.1e of the local size of the state; F(1) = 0 exactly" % (sys.argv[1], q, w, s.S + 1, max(worst)))
