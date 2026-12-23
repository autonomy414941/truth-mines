"""Tries to refine a near-profile to an exact profile with the two-sided solver (Levenberg-Marquardt at fixed kappa, weight 16 (1-x)^{-6}).
Usage: refine_candidate.py SEED KAPPA J H n XM OUT [ITERATIONS]. The first guess for the centre data is F(XM)/(1-XM). Needs two_sided_library.so in the current directory.
"""
import sys, numpy as np, ctypes
from scipy.integrate import solve_ivp
seed = [float(t) for t in open(sys.argv[1]).read().split()][1:]; kap = float(sys.argv[2]); J, H, n = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); xm = float(sys.argv[6])
J0 = (len(seed) - 1) // 2; a = np.zeros(2 * J); a[:2 * min(J, J0)] = seed[:2 * min(J, J0)]; T = np.exp(seed[-1])
HH, nn, p = 24, 128, 7; odd = 2 * np.arange(HH) + 1; w = 2 * np.pi * odd / T; tau = np.pi * np.arange(nn) / nn; E = np.exp(1j * np.outer(tau, odd))
grid = lambda c: (E @ c).real; spec = lambda g: 2 / nn * (E.conj().T @ g)
cone = np.zeros(HH, complex); cone[:J] = a[0::2] - 1j * a[1::2]
K, x0 = 24, .01; Fk, Gk = [cone], []; gk = [16.]
for k in range(K): gk.append(gk[-1] * (p - 1 + k) / (k + 1))
for k in range(K):
    fs = np.array([grid(c) for c in Fk]); pw = np.zeros_like(fs); pw[0] = 1
    for _ in range(p): pw = np.array([sum(pw[i] * fs[j - i] for i in range(j + 1)) for j in range(k + 1)])
    Gk.append(spec(sum(gk[i] * pw[k - i] for i in range(k + 1))) / (k + kap + 1j * w)); Fk.append(Gk[-1] / (k + 1))
y0 = np.concatenate([sum(c * x0**k for k, c in enumerate(Fk)), sum(c * x0**k for k, c in enumerate(Gk))])
def rhs(lx, y):
    x = np.exp(lx); F, G = y[:HH], y[HH:]; return np.concatenate([x * G, 16 * (1 - x)**-6. * spec(grid(F)**p) - (kap + 1j * w) * G])
s = solve_ivp(rhs, (np.log(x0), np.log(xm)), y0, method="DOP853", rtol=1e-11, atol=1e-13); F = s.y[:HH, -1]; print("status", s.status, "sup F(%.2f) %.4f sup cone %.4f" % (xm, abs(grid(F)).max(), abs(grid(cone)).max()))
m = (F / (1 - xm))[:J]; z = np.concatenate([a, np.column_stack([m.real, -m.imag]).ravel(), [np.log(T), kap]])
# rotate the phase so that the sine part of the first centre mode vanishes
ph = np.arctan2(z[2 * J + 1], z[2 * J])
for b in (0, 2 * J):
    for j in range(J):
        A = (2 * j + 1) * ph; c, q = z[b + 2 * j], z[b + 2 * j + 1]; z[b + 2 * j], z[b + 2 * j + 1] = c * np.cos(A) + q * np.sin(A), -c * np.sin(A) + q * np.cos(A)
lib = ctypes.CDLL("./two_sided_library.so"); D = ctypes.POINTER(ctypes.c_double); dp = lambda v: v.ctypes.data_as(D)
def res(z): r = np.zeros(4 * H + 1); return r if lib.residual(dp(z), J, H, n, ctypes.c_double(1), ctypes.c_double(16), dp(r)) else None
def jac(z): A = np.zeros((4 * H + 1, len(z))); return A if lib.jacobian(dp(z), J, H, n, ctypes.c_double(1), ctypes.c_double(16), ctypes.c_double(1e-6), dp(A)) else None
r = res(z)
if r is None: sys.exit("start fails")
mu = 1e-3
for it in range(int(sys.argv[8]) if len(sys.argv) > 8 else 60):
    A = jac(z)[:, :-1]; f = np.linalg.norm(r); ok = False
    for _ in range(10):
        N = A.T @ A; d = np.linalg.solve(N + mu * np.diag(np.diag(N) + 1e-9), A.T @ r); zn = z.copy(); zn[:-1] -= d; rn = res(zn)
        if rn is not None and np.linalg.norm(rn) < f: z, r, ok = zn, rn, True; mu = max(mu * .2, 1e-14); break
        mu *= 6
    if it % 5 == 0 or not ok: print("it %d |res| %.2e omega %.4f mu %.0e" % (it, np.linalg.norm(r), 2 * np.pi / np.exp(z[-2]), mu), flush=True)
    if not ok or np.linalg.norm(r) < 1e-7 or abs(np.linalg.norm(r)-f) < 1e-6*f: break
print("final |res| %.2e omega %.5f kappa %.4f, last modes %.0e %.0e" % (np.linalg.norm(r), 2 * np.pi / np.exp(z[-2]), z[-1], np.hypot(*z[2*J-2:2*J]), np.hypot(*z[4*J-2:4*J])))
open(sys.argv[7], "w").write(" ".join("%.16g" % v for v in z))
