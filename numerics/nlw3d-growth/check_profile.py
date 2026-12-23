"""Independent check of a real radial DSS profile (weight 16 (1-x)^{-6}, p = 7): evolves the cone data with scipy's DOP853 in x, mode by mode, without the
continuation code, and reports the size of F near the centre x = 1. Argument: solution file "c1 s1 c3 s3 ... m1 n1 ... log T kappa".
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

z = np.array([float(t) for t in open(sys.argv[1]).read().split()])
J = (len(z) - 2) // 4
T, kap = np.exp(z[-2]), z[-1]
H, n, p = 24, 128, 7
cone = np.zeros(H, complex)
cone[:J] = z[0:2 * J:2] - 1j * z[1:2 * J:2]          # F = Re sum c_j exp(i w_j tau)
mdat = z[2 * J:4 * J:2] - 1j * z[2 * J + 1:4 * J:2]  # -F_x(1, .)
odd = 2 * np.arange(H) + 1
w = 2 * np.pi * odd / T
tau = np.pi * np.arange(n) / n
E = np.exp(1j * np.outer(tau, odd))
grid = lambda c: (E @ c).real
spec = lambda g: 2.0 / n * (E.conj().T @ g)
g = lambda x: 16.0 * (1 - x) ** (-(p - 1))


def rhs(lx, y):  # y = (F, G = F_x) in log x: F' = x G, G' = g F^p - (kap + i w) G
    x = np.exp(lx)
    F, G = y[:H], y[H:]
    return np.concatenate([x * G, g(x) * spec(grid(F) ** p) - (kap + 1j * w) * G])


# Taylor series of the smooth solution at x = 0: (k + kap + i w) G_k = [g F^p]_k, F_{k+1} = G_k/(k+1). It selects the smooth solution; for kap < 0 the others grow like x^{-kap}.
K, x0 = 24, 0.01
Fk, Gk = [cone], []
gk = [16.0]
for k in range(K):
    gk.append(gk[-1] * (p - 1 + k) / (k + 1))
for k in range(K):
    fs = np.array([grid(c) for c in Fk])  # coefficient k of F^p by repeated multiplication of truncated series
    pw = np.zeros_like(fs)
    pw[0] = 1.0
    for _ in range(p):
        pw = np.array([sum(pw[i] * fs[j - i] for i in range(j + 1)) for j in range(k + 1)])
    N = spec(sum(gk[i] * pw[k - i] for i in range(k + 1)))
    Gk.append(N / (k + kap + 1j * w))
    Fk.append(Gk[-1] / (k + 1))
y0 = np.concatenate([sum(c * x0**k for k, c in enumerate(Fk)), sum(c * x0**k for k, c in enumerate(Gk))])
print("last Taylor term at the start: %.1e" % (np.abs(Fk[-1]).max() * x0**K))
pts = np.array([0.2, 0.5, 0.8, 0.9, 0.95])
s = solve_ivp(rhs, (np.log(x0), np.log(0.95)), y0, method="DOP853", rtol=1e-12, atol=1e-14, t_eval=np.log(pts))
print("kappa", kap, "omega", 2 * np.pi / T, "status", s.status)
if s.status != 0:
    sys.exit("integration failed")
sup0 = np.abs(grid(cone)).max()
m = np.zeros(H, complex)
m[:J] = mdat
for i, x in enumerate(pts):
    F = grid(s.y[:H, i])
    lin = grid(m) * (1 - x)
    print(f"x={x:.2f}  sup|F|={np.abs(F).max():.5f}   sup|F|/(1-x)={np.abs(F).max()/(1-x):.5f}   sup|F-(1-x)m|/(1-x)={np.abs(F-lin).max()/(1-x):.5f}")
print(f"sup|F| on the cone {sup0:.5f}; centre data sup|m| {np.abs(grid(m)).max():.5f}")
