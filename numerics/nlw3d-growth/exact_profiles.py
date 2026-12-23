"""Real radial discretely self-similar profiles for p = 7 by multiple shooting in y = ln x, with free waves propagated exactly.

With U = T-t-r, V = T-t+r, x = U/V (x = 0 light cone, x = 1 centre), tau = -ln V and mu = (d-1)/2, the profile equation is
    (x d_x + kap + d_tau) F_x = C (1-x)^{-6 mu} F^7 + mu (mu-1) (1-x)^{-2} F,   F = (1-x)^mu H,   F, H smooth on [0,1],
antiperiodic in tau with base frequency w: F = 2 Re sum_{n odd} F_n(x) e^{i n w tau}.
Family "dim":   real dimension d;  kap = 4/3 - mu, C = 2^{6 mu}/4.     d = 3 gives kap = 1/3, C = 16, no potential.
Family "kappa": mu = 1, C = 16 (the weight of d = 3) with kap as a free parameter; only kap = 1/3 is the wave equation in d = 3.
Family "model": the model problem of Part 2, weight 1 and F(1,.) = 0, with kap as a free parameter.
With P = x F_x and lam = 1 - kap - i n w: P' = lam P + x N, (F - P/lam)' = -x N/lam. The waves x^{-i n w}, which are not smooth at x = 0,
are therefore treated exactly (ETDRK4); grids that do not resolve them for large n give spurious profiles.
Unknowns: F_n(0), (F, P) at the nodes, H_n(1), the parameter q (d or kap) and w. Equations: all jumps vanish, plus a phase condition.
The Jacobian is the exact derivative of the discretised flow: the smallest singular values are about 1e-6, so approximate Jacobians fail."""
import ctypes, os, sys, time, warnings
import numpy as np
from scipy.linalg import solve_banded
warnings.filterwarnings("ignore")
DP = ctypes.POINTER(ctypes.c_double)
LIB = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "flow.so"))
LIB.flow.argtypes = [ctypes.c_int] * 3 + [DP] * 2 + [ctypes.c_double] * 5 + [DP] * 2 + [ctypes.c_int] + [DP] * 5
LIB.flow.restype = None


class Shooting:
    def __init__(s, fam, M, nodes, ns, x0, dc, K=40):
        s.fam, s.M, s.nodes, s.ns, s.x0, s.dc, s.K = fam, M, np.asarray(nodes), ns, x0, dc, K
        s.k = 2 * np.arange(M) + 1
        s.NT = 8 * M + 2
        th = np.pi * np.arange(s.NT) / s.NT
        s.E = np.exp(1j * np.outer(th, s.k))
        s.Ec = s.E.conj().T / s.NT
        s.S = len(nodes)
        yn = np.concatenate([[np.log(x0)], nodes])
        yc = np.log1p(-dc)
        # segments 0..S-1 run forwards between nodes, segment S runs backwards from the centre series to the last node
        s.ya = np.concatenate([yn[:-1], [yc]])
        s.yb = np.concatenate([yn[1:], [yn[-1]]])
        a = np.arange(M)
        s.ia, s.ib = a[:, None] - a[None], a[:, None] + a[None] + 1
        s.b = 4 * M
        s.N = s.b * (s.S + 1)
        s.n = s.N + 2
        s.ip = s.N - M  # Im H_1(1)
        s.u = np.zeros(s.N)
        s.u[-s.b:] = np.random.default_rng(3).normal(size=s.b)

    def par(s, q):
        """kap, mu, C, potential, weight exponent e (weight C (1-x)^{-e})"""
        if s.fam == "kappa":
            return q, 1., 16., 0., 6.
        if s.fam == "model":
            return q, 1., 1., 0., 0.
        mu = (q - 1) / 2
        return 4 / 3 - mu, mu, 2**(6 * mu) / 4, mu * (mu - 1), 6 * mu

    # ---- packing
    def unpack(s, z):
        M, S = s.M, s.S
        c = lambda a: a[..., :M] + 1j * a[..., M:2 * M]
        st = z[2 * M:2 * M + 4 * M * S].reshape(S, 4 * M)
        return c(z[:2 * M]), c(st), c(st[:, 2 * M:]), c(z[s.N - 2 * M:s.N]), z[-2], z[-1]

    def pack(s, h, F, P, c, q, w):
        r = lambda a: np.concatenate([a.real, a.imag], -1)
        return np.concatenate([r(h), np.concatenate([r(F), r(P)], -1).ravel(), r(c), [q, w]])

    # ---- power series at the two ends; tang=True also returns the derivative with respect to the 2M real data
    def _powers(s, A, k, F2, F4, F6):
        F2[k] = (A[:k + 1] * A[k::-1]).sum(0)
        F4[k] = (F2[:k + 1] * F2[k::-1]).sum(0)
        F6[k] = (F4[:k + 1] * F2[k::-1]).sum(0)

    def cone(s, h, q, w, tang=False, raw=False):
        kap, mu, C, cp, e = s.par(q)
        K, M = s.K, s.M
        g = C * np.cumprod(np.concatenate([[1.], (np.arange(1, K + 1) + e - 1) / np.arange(1, K + 1)]))
        a, A = np.zeros((K + 1, M), complex), np.zeros((K + 1, s.NT))
        a[0], A[0] = h, 2 * (s.E @ h).real
        F2, F4, F6, G6 = (np.zeros((K, s.NT)) for _ in range(4))
        lm = kap + 1j * s.k * w
        if tang:
            d, D = np.zeros((K + 1, M, 2 * M), complex), np.zeros((K + 1, s.NT, 2 * M))
            d[0] = np.concatenate([np.eye(M), 1j * np.eye(M)], 1)
            D[0] = 2 * (s.E @ d[0]).real
        for k in range(K):
            s._powers(A, k, F2, F4, F6)
            G6[k] = (g[k::-1, None] * F6[:k + 1]).sum(0)
            pot = cp * np.arange(k + 1, 0, -1)
            den = (k + 1) * (k + lm)
            a[k + 1] = (s.Ec @ (G6[k::-1] * A[:k + 1]).sum(0) + pot @ a[:k + 1]) / den
            A[k + 1] = 2 * (s.E @ a[k + 1]).real
            if tang:
                d[k + 1] = (s.Ec @ np.einsum("jt,jtc->tc", 7 * G6[k::-1], D[:k + 1]) + np.tensordot(pot, d[:k + 1], 1)) / den[:, None]
                D[k + 1] = 2 * (s.E @ d[k + 1]).real
        if raw:
            return a
        p = s.x0**np.arange(K + 1)
        r = p * np.arange(K + 1)
        return (p @ a, r @ a) + ((np.tensordot(p, d, 1), np.tensordot(r, d, 1)) if tang else (None, None))

    def centre(s, c, q, w, tang=False, raw=False):
        kap, mu, C, cp, e = s.par(q)
        K, M = s.K, s.M
        sh = int(round(6 * mu - e)) + 1  # the nonlinear term enters the recursion with this shift
        a, A = np.zeros((K + 1, M), complex), np.zeros((K + 1, s.NT))
        a[0], A[0] = c, 2 * (s.E @ c).real
        F2, F4, F6 = (np.zeros((K, s.NT)) for _ in range(3))
        lm = kap + 1j * s.k * w
        if tang:
            d, D = np.zeros((K + 1, M, 2 * M), complex), np.zeros((K + 1, s.NT, 2 * M))
            d[0] = np.concatenate([np.eye(M), 1j * np.eye(M)], 1)
            D[0] = 2 * (s.E @ d[0]).real
        for k in range(K):
            co, den = 2 * mu * k + k * (k - 1) + cp + lm * (mu + k), (k + 1) * (2 * mu + k)
            a[k + 1] = co * a[k] / den
            if tang:
                d[k + 1] = co[:, None] * d[k] / den
            j = k - sh
            if j >= 0:
                a[k + 1] += C * (s.Ec @ (F6[j::-1] * A[:j + 1]).sum(0)) / den
                if tang:
                    d[k + 1] += C * (s.Ec @ np.einsum("jt,jtc->tc", 7 * F6[j::-1], D[:j + 1])) / den
            s._powers(A, k, F2, F4, F6)
            A[k + 1] = 2 * (s.E @ a[k + 1]).real
            if tang:
                D[k + 1] = 2 * (s.E @ d[k + 1]).real
        if raw:
            return a
        t = s.dc
        p = t**(mu + np.arange(K + 1))
        r = -(1 - t) * (mu + np.arange(K + 1)) * t**(mu - 1 + np.arange(K + 1))
        return (p @ a, r @ a) + ((np.tensordot(p, d, 1), np.tensordot(r, d, 1)) if tang else (None, None))

    # ---- flow over all segments (compiled, see flow.cpp); states as real arrays (re, im)
    def flow(s, F, P, q, w, ns, tang=None, keep=None):
        kap, mu, C, cp, e = s.par(q)
        M, n = s.M, s.S + 1
        r = lambda a: np.ascontiguousarray(np.concatenate([a.real, a.imag], 1), float)
        c = lambda a: a[..., :M] + 1j * a[..., M:]
        F, P = r(F), r(P)
        ptr = lambda a: a.ctypes.data_as(DP) if a is not None else None
        nc = 0
        dF = dP = kY = kF = kP = None
        if tang is not None:  # columns first, then the 2M real components
            dF, dP = (np.ascontiguousarray(np.transpose(r(a), (0, 2, 1))) for a in tang)
            nc = dF.shape[1]
        if keep is not None:
            kY, kF, kP = np.zeros((n, ns)), np.zeros((n, ns, 2 * M)), np.zeros((n, ns, 2 * M))
        LIB.flow(M, n, ns, ptr(s.ya), ptr(s.yb), kap, w, e / 6, C, cp, ptr(F), ptr(P), nc, ptr(dF), ptr(dP), ptr(kY), ptr(kF), ptr(kP))
        if keep is not None:
            keep.append((kY.ravel(), c(kF.reshape(-1, 2 * M)), c(kP.reshape(-1, 2 * M))))
        if nc:
            return c(F), c(P), np.transpose(dF, (0, 2, 1)), np.transpose(dP, (0, 2, 1))
        return c(F), c(P), None, None

    def res(s, z, refine=1, keep=None):
        """jumps at the nodes; refine multiplies the number of steps of the residual grid"""
        S = s.S
        h, F, P, c, q, w = s.unpack(z)
        F0, P0, _, _ = s.cone(h, q, w)
        F1, P1, _, _ = s.centre(c, q, w)
        a, b, _, _ = s.flow(np.concatenate([F0[None], F[:S - 1], F1[None]]), np.concatenate([P0[None], P[:S - 1], P1[None]]), q, w, int(s.ns * refine), keep=keep)
        a, b = a - np.concatenate([F, F[S - 1:]]), b - np.concatenate([P, P[S - 1:]])
        return np.concatenate([a.real, a.imag, b.real, b.imag], 1).ravel()

    # ---- linear algebra
    def jac(s, z):
        M, S, b = s.M, s.S, s.b
        h, F, P, c, q, w = s.unpack(z)
        F0, P0, d0, e0 = s.cone(h, q, w, True)
        F1, P1, d1, e1 = s.centre(c, q, w, True)
        I = np.concatenate([np.eye(M), 1j * np.eye(M)], 1)
        dF, dP = np.zeros((S + 1, M, b), complex), np.zeros((S + 1, M, b), complex)
        dF[1:S, :, :2 * M], dP[1:S, :, 2 * M:] = I, I
        dF[0, :, :2 * M], dP[0, :, :2 * M] = d0, e0
        dF[S, :, 2 * M:], dP[S, :, 2 * M:] = d1, e1
        _, _, tF, tP = s.flow(np.concatenate([F0[None], F[:S - 1], F1[None]]), np.concatenate([P0[None], P[:S - 1], P1[None]]), q, w, s.ns, (dF, dP))
        s.T = T = np.concatenate([tF, tP], 1)
        kl, ku = 6 * M, 4 * M
        ab = np.zeros((kl + ku + 1, s.N))

        def put(r0, c0, B):
            i, j = np.meshgrid(np.arange(B.shape[0]), np.arange(B.shape[1]), indexing="ij")
            np.add.at(ab, (ku + (r0 + i - c0 - j).ravel(), (c0 + j).ravel()), B.ravel())
        put(0, 0, T[0][:, :2 * M])
        for j in range(1, S):
            put(j * b, 2 * M + (j - 1) * b, T[j])
        put(S * b, 2 * M + S * b, T[S][:, 2 * M:])
        i = np.arange(b)
        for j in range(S):
            ab[ku - 2 * M, 2 * M + j * b + i] -= 1
        ab[ku + 2 * M, 2 * M + (S - 1) * b + i] -= 1
        r = np.arange(S * b, s.N)
        ab[ku + r - s.ip, s.ip] += s.u[r]  # the phase condition removes the kernel of the time translation
        e = 1e-6
        col = []
        for j in (-2, -1):
            zp, zm = z.copy(), z.copy()
            zp[j] += e
            zm[j] -= e
            col.append((s.res(zp) - s.res(zm)) / (2 * e))
        s.C, s.ab, s.klu = np.stack(col, 1), ab, (kl, ku)

    def lin(s, r, ph, ar, row):
        """solves J d = r, (phase entry of d) = ph, row.d = ar"""
        X = solve_banded(s.klu, s.ab, np.column_stack([r + s.u * ph, s.C]), check_finite=False)
        G = np.array([[X[s.ip, 1], X[s.ip, 2]], [row[:s.N] @ X[:, 1] - row[-2], row[:s.N] @ X[:, 2] - row[-1]]])
        y = np.linalg.solve(G, np.array([X[s.ip, 0] - ph, row[:s.N] @ X[:, 0] - ar]))
        return np.concatenate([X[:, 0] - X[:, 1:] @ y, y])

    def weights(s, z):
        """squares of the scales used for step lengths: values relative to (1-x)^mu, P relative to the frequency"""
        mu = s.par(z[-2])[1]
        t = -np.expm1(s.nodes)[:, None]
        o = np.ones(2 * s.M)
        f = np.tile(t**(-2 * mu), (1, 2 * s.M))
        p = np.tile(1 / ((s.k * z[-1])**2 + (mu * (1 - t) / t)**2) * t**(-2 * mu), (1, 2))
        return np.concatenate([o, np.concatenate([f, p], 1).ravel() * 6 / s.S, o, [1., .02]])

    def newton(s, z, row, rhs, it=8, tol=1e-7, cap=.3, verbose=False):
        z = z.copy()
        W = np.sqrt(s.weights(z))
        for i in range(it):
            r = s.res(z)
            if not np.isfinite(r).all():
                return None
            s.jac(z)
            try:
                d = s.lin(r, z[s.ip], row @ z - rhs, row)
            except (np.linalg.LinAlgError, ValueError):
                return None
            q = np.abs(d * W)[:-1].max()
            if verbose:
                print("    it %d jump %.1e step %.1e q %.7f w %.6f" % (i, np.abs(r).max(), q, z[-2], z[-1]), flush=True)
            if not np.isfinite(q) or q > 5:
                return None
            z -= min(1, cap / q) * d
            if q < tol:
                return z
        return None

    def tangent(s, z, row, it=5):
        """J e = 0, row.e = 1; the coarse Jacobian only preconditions the accurate directional derivative"""
        W = s.weights(z)
        e = s.lin(np.zeros(s.N), 0., 1., row)
        for _ in range(it):
            h = 1e-5 / max(1e-12, np.abs(e * np.sqrt(W)).max())
            d = s.lin((s.res(z + h * e) - s.res(z - h * e)) / (2 * h), e[s.ip], row @ e - 1, row)
            e = e - d
            s.terr = np.sqrt(np.dot(d * W, d) / np.dot(e * W, e))
            if s.terr < 1e-4:
                break
        return e

    def unit_tangent(s, z):
        W = s.weights(z)
        unit = lambda t: t / np.sqrt(np.dot(t * W, t))
        row = np.zeros(s.n)
        row[-1] = 1
        e = unit(s.tangent(z, row))
        for _ in range(2):
            e = unit(s.tangent(z, e * W))
        return e

    # ---- resolution control
    def series_starts(s, z):
        h, _, _, c, q, w = s.unpack(z)
        out = []
        for a, top in ((s.cone(h, q, w, raw=True), .06), (s.centre(c, q, w, raw=True), .06)):
            m = np.abs(a).max(1)
            k = np.arange(s.K + 1)
            x = top
            while x > 1e-4 and (m[-3:].max() * x**(s.K - 1) > 1e-13 or (m * x**k).max() > 30 * m[0]):
                x *= .85
            out.append(x)
        return out

    def trace(s, z):
        keep = []
        s.res(z, keep=keep)
        y = np.concatenate([a[0] for a in keep])
        o = np.argsort(y, kind="stable")
        F, P = np.concatenate([a[1] for a in keep])[o], np.concatenate([a[2] for a in keep])[o]
        y = y[o]
        k = np.concatenate([[True], np.diff(y) > 1e-12])
        return y[k], F[k], P[k]

    def tails(s, z):
        """size of the last two harmonics relative to the first, for the data at both ends and F at the nodes, and for P"""
        h, F, P, c, _, _ = s.unpack(z)
        A, B = np.abs(np.concatenate([h[None], F, c[None]])), np.abs(P)
        return A[:, -2:].max() / A[:, 0].max(), B[:, -2:].max() / B[:, 0].max()

    def regrid(s, z, M, den, floor=.3, S=None):
        """the same solution on nodes that equidistribute its rate of change (den radians per segment)"""
        y, F, P = s.trace(z)
        x0, dc = s.series_starts(z)
        mu = s.par(z[-2])[1]
        H = F / (-np.expm1(y)[:, None])**mu
        m = floor + np.sqrt((np.abs(np.gradient(H, y, axis=0))**2 * s.k**2).sum(1) / ((np.abs(H)**2).sum(1) + 1e-3 * (np.abs(H)**2).sum(1).max()))
        cum = np.concatenate([[0], np.cumsum((m[1:] + m[:-1]) / 2 * np.diff(y))])
        S = S or max(6, min(240, int(np.ceil(cum[-1] / den))))
        idx = np.unique(np.clip(np.searchsorted(y, np.interp(np.linspace(0, cum[-1], S + 2)[1:-1], cum, y)), 1, len(y) - 2))
        idx = idx[(y[idx] > np.log(1.5 * x0)) & (y[idx] < np.log1p(-1.5 * dc))]
        n = Shooting(s.fam, M, y[idx], s.ns, x0, dc, s.K)
        cut = lambda a: np.pad(a, [(0, 0)] * (a.ndim - 1) + [(0, max(0, M - a.shape[-1]))])[..., :M]
        h, _, _, c, q, w = s.unpack(z)
        return n, n.pack(cut(h), cut(F[idx]), cut(P[idx]), cut(c), q, w)


def save(name, s, z, t):
    """text file: family, harmonics, steps, x0, dc; nodes; unknowns; tangent (17 digits)"""
    f = lambda a: " ".join("%.17g" % v for v in a)
    with open(name, "w") as o:
        o.write("%s %d %d %.17g %.17g\n%s\n%s\n%s\n" % (s.fam, s.M, s.ns, s.x0, s.dc, f(s.nodes), f(z), f(t)))


def load(name, ns=None):
    if name.endswith(".npz"):
        f = np.load(name)
        return Shooting(str(f["fam"]), int(f["M"]), f["nodes"], ns or int(f["ns"]), float(f["x0"]), float(f["dc"])), f["z"], f["t"]
    a = open(name).read().split("\n")
    h = a[0].split()
    v = [np.array([float(t) for t in b.split()]) for b in a[1:4]]
    return Shooting(h[0], int(h[1]), v[0], ns or int(h[2]), float(h[3]), float(h[4])), v[1], v[2]
