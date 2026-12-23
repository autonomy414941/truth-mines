"""Pseudo-arclength continuation in kappa of real radial DSS profiles (two-sided shooting, central differences, tangent from the SVD).
Usage: cont.py SOLUTION J H n STEP STEPS SECONDS OUT DIRECTION [scale]   (weight 16 (1-x)^{-6})"""
import ctypes, sys, time
import numpy as np
lib = ctypes.CDLL("./two_sided_library.so"); D = ctypes.POINTER(ctypes.c_double); dp = lambda a: a.ctypes.data_as(D)
for f in (lib.residual, lib.jacobian): f.restype = ctypes.c_int
z0 = np.array([float(t) for t in open(sys.argv[1]).read().split()]); J0 = (len(z0) - 2) // 4
J, H, n = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); ds = float(sys.argv[5]); steps = int(sys.argv[6]); tl = float(sys.argv[7]); out = sys.argv[8]; sgn = float(sys.argv[9])
S, CW = 1.0, 16.0
def res(z):
    r = np.zeros(4 * H + 1); ok = lib.residual(dp(z), J, H, n, ctypes.c_double(S), ctypes.c_double(CW), dp(r)); return r if ok else None
def jac(z):
    A = np.zeros((4 * H + 1, len(z))); ok = lib.jacobian(dp(z), J, H, n, ctypes.c_double(S), ctypes.c_double(CW), ctypes.c_double(1e-6), dp(A)); return A if ok else None
z = np.zeros(4 * J + 2); k = 2 * min(J, J0); z[:k] = z0[:k]; z[2 * J:2 * J + k] = z0[2 * J0:2 * J0 + k]; z[-2:] = z0[-2:]
def newton(z, t=None, zp=None, dsv=0.0, it=9, tol=2e-9):
    r = res(z)
    if r is None: return None, 9, None
    last = np.linalg.norm(r)
    for q in range(it):
        A = jac(z)
        if A is None: return None, 9, None
        if t is None: B, b = A, r
        else: B, b = np.vstack([A, t]), np.append(r, t @ (z - zp) - dsv)
        d = np.linalg.lstsq(B, b, rcond=1e-6)[0]; lam = 1.0
        while True:
            zn = z - lam * d; rn = res(zn)
            if rn is not None and np.linalg.norm(rn) < max(1.5 * last, 1e-7): break
            lam *= .5
            if lam < .05: return None, last, A
        z, r, new = zn, rn, np.linalg.norm(rn); done = np.linalg.norm(lam * d) < 1e-7 or abs(new - last) < 1e-3 * last and new < 1e-5; last = new
        if done: break
    return z, last, A
t0 = time.time(); z, r, A = newton(z)
def tangent(A, old=None):
    v = np.linalg.svd(A)[2][-1]; return v if old is None else v * np.sign(v @ old)
def show(z, r, t): print("kap=%.5f omega=%.4f |res|=%.1e last modes %.0e %.0e  dkap/dlogT=%.3f (%.0fs)" % (z[-1], 2 * np.pi / np.exp(z[-2]), r, np.hypot(z[2*J-2], z[2*J-1]), np.hypot(z[4*J-2], z[4*J-1]), t[-1] / t[-2], time.time() - t0), flush=True)
t = tangent(jac(z)); t *= sgn * np.sign(t[-1]); show(z, r, t); q = 0
while q < steps and time.time() - t0 < tl:
    y, r, A = newton(z + ds * t, t, z, ds)
    if y is None or r > 3e-5: ds *= .5; print("   step -> %.4f (res %.1e)" % (ds, r)); 
    else:
        tn = tangent(A, t); c = tn @ t; z, t = y, tn; q += 1; show(z, r, t); open(out, "w").write(" ".join("%.16g" % v for v in z)); np.save(out + ".hist%03d.npy" % q, z)
        if c > .98: ds = min(ds * 1.4, .3)
        elif c < .9: ds *= .6
    if ds < 1e-4: break
