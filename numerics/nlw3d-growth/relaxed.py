"""Relaxed profiles: how far is a given kappa from having an exact profile?
The first harmonic of x F_x may contain an ingoing wave C x^(1-kap-iw), which is not smooth at the light cone. C is the coefficient at x = 1, and
    D = |C|/(w |F(0)|)
does not depend on the start x0 (up to about 1%). D = 0 is an exact profile; the linear solution F = h (1 - x^(1-kap-iw)) has D = 1.
For fixed kappa the relaxed profiles form a surface. C varies almost only in one direction on it, so that at fixed w the smallest defect is reached where the component of C
along this direction vanishes.
  relaxed.py FILE OUT SECONDS KAPPA1 KAPPA2 ...     raises kappa at fixed w from an exact (or relaxed) profile, prints the smallest defect for each kappa, writes OUT_KAPPA.txt"""
from exact_profiles import *


class Relaxed(Shooting):
    def __init__(s, *a, **k):
        super().__init__(*a, **k)
        s.n = s.N + 4

    def res(s, z, refine=1, keep=None):
        S, N = s.S, s.N
        h, F, P, c, q, w = s.unpack(z[:N + 2])
        F0, P0, _, _ = s.cone(h, q, w)
        lam = 1 - s.par(q)[0] - 1j * w
        cc = (z[N + 2] + 1j * z[N + 3]) * np.exp(lam * np.log(s.x0))
        F0, P0 = F0.copy(), P0.copy()
        F0[0] += cc / lam
        P0[0] += cc
        F1, P1, _, _ = s.centre(c, q, w)
        a, b, _, _ = s.flow(np.concatenate([F0[None], F[:S - 1], F1[None]]), np.concatenate([P0[None], P[:S - 1], P1[None]]), q, w, int(s.ns * refine), keep=keep)
        a, b = a - np.concatenate([F, F[S - 1:]]), b - np.concatenate([P, P[S - 1:]])
        return np.concatenate([a.real, a.imag, b.real, b.imag], 1).ravel()

    def jac(s, z):
        M, S, b, N = s.M, s.S, s.b, s.N
        h, F, P, c, q, w = s.unpack(z[:N + 2])
        lam = 1 - s.par(q)[0] - 1j * w
        ec = np.exp(lam * np.log(s.x0))
        cc = (z[N + 2] + 1j * z[N + 3]) * ec
        F0, P0, d0, e0 = s.cone(h, q, w, True)
        F0, P0 = F0.copy(), P0.copy()
        F0[0] += cc / lam
        P0[0] += cc
        F1, P1, d1, e1 = s.centre(c, q, w, True)
        I = np.concatenate([np.eye(M), 1j * np.eye(M)], 1)
        dF, dP = np.zeros((S + 1, M, b), complex), np.zeros((S + 1, M, b), complex)
        dF[1:S, :, :2 * M], dP[1:S, :, 2 * M:] = I, I
        dF[0, :, :2 * M], dP[0, :, :2 * M] = d0, e0
        dF[0, 0, 2 * M], dF[0, 0, 2 * M + 1], dP[0, 0, 2 * M], dP[0, 0, 2 * M + 1] = ec / lam, 1j * ec / lam, ec, 1j * ec
        dF[S, :, 2 * M:], dP[S, :, 2 * M:] = d1, e1
        _, _, tF, tP = s.flow(np.concatenate([F0[None], F[:S - 1], F1[None]]), np.concatenate([P0[None], P[:S - 1], P1[None]]), q, w, s.ns, (dF, dP))
        s.T = T = np.concatenate([tF, tP], 1)
        kl, ku = 6 * M, 4 * M
        ab = np.zeros((kl + ku + 1, N))
        if not hasattr(s, "ij"):
            i, j = np.meshgrid(np.arange(b), np.arange(2 * M), indexing="ij")
            s.ij = i.ravel(), j.ravel()
            i, j = np.meshgrid(np.arange(b), np.arange(b), indexing="ij")
            s.ij2 = i.ravel(), j.ravel()

        def put(r0, c0, B):
            i, j = s.ij if B.shape[1] == 2 * M else s.ij2
            np.add.at(ab, (ku + r0 + i - c0 - j, c0 + j), B.ravel())
        put(0, 0, T[0][:, :2 * M])
        for j in range(1, S):
            put(j * b, 2 * M + (j - 1) * b, T[j])
        put(S * b, 2 * M + S * b, T[S][:, 2 * M:])
        i = np.arange(b)
        for j in range(S):
            ab[ku - 2 * M, 2 * M + j * b + i] -= 1
        ab[ku + 2 * M, 2 * M + (S - 1) * b + i] -= 1
        r = np.arange(S * b, N)
        ab[ku + r - s.ip, s.ip] += s.u[r]
        e = 1e-6
        col = []
        for j in (N, N + 1):
            zp, zm = z.copy(), z.copy()
            zp[j] += e
            zm[j] -= e
            col.append((s.res(zp) - s.res(zm)) / (2 * e))
        for j in (0, 1):
            v = np.zeros(N)
            v[:b] = T[0][:, 2 * M + j]
            col.append(v)
        s.C, s.ab, s.klu = np.stack(col, 1), ab, (kl, ku)

    def factor(s, r, ph):
        """X: solutions for the right-hand side and for the four parameters"""
        return solve_banded(s.klu, s.ab, np.column_stack([r + s.u * ph, s.C]), check_finite=False)

    def lin(s, r, ph, rows, rhs):
        """J d = r, phase entry = ph, rows.d = rhs (3 rows)"""
        X = s.factor(r, ph)
        A = np.vstack([X[s.ip, 1:], np.array([row[:s.N] @ X[:, 1:] - row[s.N:] for row in rows])])
        y = np.linalg.solve(A, np.concatenate([[X[s.ip, 0] - ph], [row[:s.N] @ X[:, 0] - v for row, v in zip(rows, rhs)]]))
        return np.concatenate([X[:, 0] - X[:, 1:] @ y, y])

    def basis(s, W, fixed):
        """W-orthonormal basis of the tangent space with the parameters in `fixed` (0 kappa, 1 w, 2, 3 c) held"""
        X = s.factor(np.zeros(s.N), 0.)[:, 1:]
        cons = [X[s.ip]] + [np.eye(4)[j] for j in fixed]
        Y = np.linalg.svd(np.array(cons))[2][len(cons):]
        D = np.array([np.concatenate([-X @ y, y]) for y in Y])
        Q = []
        for d in D:
            for g in Q:
                d = d - np.dot(d * W, g) * g
            Q.append(d / np.sqrt(np.dot(d * W, d)))
        return np.array(Q)

    def weights(s, z):
        W = Shooting.weights(s, z[:s.N + 2])
        return np.concatenate([W, np.full(2, s.x0**(2 - 2 * z[s.N]) / z[s.N + 1]**2)])

    def newton(s, z, rows, rhs, it=10, tol=1e-8, cap=.3, lmin=1e-3):
        """damped Newton with three linear constraints"""
        z = z.copy()
        W = s.weights(z)
        nrm = lambda d: np.sqrt(np.dot(d * W, d))
        r = s.res(z)
        for i in range(it):
            if not np.isfinite(r).all():
                return None
            s.jac(z)
            try:
                d = s.lin(r, z[s.ip], rows, [row @ z - v for row, v in zip(rows, rhs)])
            except (np.linalg.LinAlgError, ValueError):
                return None
            q = nrm(d)
            if not np.isfinite(q) or q > 20:
                return None
            lam = min(1, cap / q)
            while True:
                zn = z - lam * d
                rn = s.res(zn)
                if np.isfinite(rn).all():
                    db = s.lin(rn, zn[s.ip], rows, [row @ zn - v for row, v in zip(rows, rhs)])
                    if nrm(db) < (1 - lam / 4) * q or q < 1e-6:
                        break
                lam /= 3
                if lam < lmin:
                    return None
            z, r = zn, rn
            if lam == 1 and nrm(db) < tol:
                return z
        return None


def raise_kappa(s, z, target, seconds, dk=.004, wfix=True, verbose=False, dmax=.03):
    """kappa is increased; w fixed; the remaining freedom is used for the closest solution (minimal weighted change)"""
    t0 = time.time()
    N = s.N
    sg = np.sign(target - z[N])
    last = 0
    prev = None
    while abs(target - z[N]) > 1e-12 and time.time() - t0 < seconds:
        st = sg * min(dk, abs(target - z[N]))
        s.jac(z)
        W = s.weights(z)
        B = s.basis(W, [1] if wfix else [])      # tangent directions
        # minimal-norm direction with d kappa = 1
        a = B[:, N]
        d = a @ B / (a @ a)
        rows = [np.eye(1, s.n, N)[0], np.eye(1, s.n, N + 1)[0]]
        # third constraint: the component along the remaining direction (norm-orthogonal, d kappa = 0)
        v = np.array([-a[1], a[0]]) @ B if len(B) == 2 else None
        v = v / np.sqrt(np.dot(v * W, v))
        rows.append(v * W)
        g = z + st * d
        zn = s.newton(g, rows, [z[N] + st, z[N + 1], (v * W) @ g], it=8)
        if zn is None:
            dk /= 2
            if dk < 1e-6:
                print("stuck at kappa %.5f" % z[N])
                break
            continue
        z = zn
        dk = min(dk * 1.4, dmax)
        if verbose and time.time() - last > 5:
            last = time.time()
            print("  kappa %.5f w %.4f D %.5f |F(0)| %.3f dk %.4f (%.0fs)" % (z[N], z[N + 1], defect(s, z), np.linalg.norm(z[:2 * s.M]), dk, time.time() - t0), flush=True)
    return z


def rload(name):
    b, z, _ = load(name)
    s = Relaxed(b.fam, b.M, b.nodes, b.ns, b.x0, b.dc, b.K)
    return s, z if len(z) == s.n else np.concatenate([z, [0, 0]])


def defect(s, z):
    return np.hypot(z[s.N + 2], z[s.N + 3]) / z[s.N + 1] / np.linalg.norm(z[:2 * s.M])


def frame(s, z, old=None):
    s.jac(z)
    B = s.basis(s.weights(z), [0])
    C = B[:, s.N + 2:].T / z[s.N + 1]
    U, sv, _ = np.linalg.svd(C)
    u0, u1 = U[:, 0], np.array([-U[1, 0], U[0, 0]])
    if old is not None and u0 @ old < 0:
        u0, u1 = -u0, -u1
    return u0, u1, sv


def rows_for(s, u0):
    N = s.N
    r = np.zeros(s.n)
    r[N + 2:] = u0
    return [np.eye(1, s.n, N)[0], np.eye(1, s.n, N + 1)[0], r]


def polish(s, z, u0=None, it=4):
    """reach c.u0 = 0 at fixed kappa and w"""
    for _ in range(it):
        u0, u1, sv = frame(s, z, u0)
        a = u0 @ z[s.N + 2:]
        k = max(1, int(abs(a) / z[s.N + 1] * s.x0**(1 - z[s.N]) / .004))
        for v in np.linspace(a, 0, k + 1)[1:]:
            zn = s.newton(z, rows_for(s, u0), [z[s.N], z[s.N + 1], v], it=12)
            if zn is None:
                return None, u0, u1, sv
            z = zn
        if abs(frame(s, z, u0)[0] @ z[s.N + 2:]) < 1e-9 * z[s.N + 1]:
            break
    u0, u1, sv = frame(s, z, u0)
    return z, u0, u1, sv


if __name__ == "__main__":
    s, z = rload(sys.argv[1])
    out, sec, t0 = sys.argv[2], float(sys.argv[3]), time.time()
    for k in map(float, sys.argv[4:]):
        z = raise_kappa(s, z, k, sec - (time.time() - t0))
        if abs(z[s.N] - k) > 1e-9:
            print("stopped at kappa %.4f, D %.4f" % (z[s.N], defect(s, z)))
            break
        a = polish(s, z)
        if a[0] is None:
            print("kappa %.4f w %.3f: D %.5f, not minimised" % (k, z[s.N + 1], defect(s, z)), flush=True)
            continue
        z = a[0]
        print("kappa %.4f w %.3f: smallest defect D %.5f, singular values of dC %.1e %.1e (%.0fs)" % (k, z[s.N + 1], defect(s, z), *a[3], time.time() - t0), flush=True)
        save("%s_%.3f.txt" % (out, k), s, z, np.zeros(1))
