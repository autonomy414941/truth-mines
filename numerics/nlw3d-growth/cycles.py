"""Exact profiles from cycle to cycle. Along a branch kappa rises and falls with w; profiles at the same kappa in consecutive cycles differ by about one more wave
between the light cone and the centre. Each harmonic is written as w^(1/3) a_n(y) exp(i n phi(y)); a_n and phi are extrapolated at fixed y = ln x, and an affine-invariant
damped Newton method on many short segments does the rest.
  cycles.py march KAPPA OUT K0 KMAX SECONDS FILE1 FILE2 [STEPS]    FILE1, FILE2: exact profiles of cycles K0-2, K0-1; writes OUT_K.txt
  cycles.py climb FILE OUT SECONDS [DIRECTION]                     follows the branch on a fixed grid (kappa increasing for DIRECTION = 1), writes OUT_curve.txt, OUT_high.txt"""
from exact_profiles import *
from scipy.interpolate import CubicHermiteSpline, CubicSpline


def at_kappa(s, z, kap):
    """the same branch at the given kappa"""
    row = np.zeros(s.n)
    row[-2] = 1
    step = abs(kap - z[-2])
    while abs(kap - z[-2]) > 1e-12:
        s.jac(z)
        t = s.unit_tangent(z)
        st = np.sign(kap - z[-2]) * min(step, abs(kap - z[-2]))
        zn = s.newton(z + t * st / t[-2], row, z[-2] + st, it=12, cap=.2)
        if zn is None:
            step /= 2
            if step < 1e-6:
                sys.exit("no solution at this kappa")
            continue
        z = zn
    return z


class Shape:
    """amplitudes a_n and phase phi on the grid Y"""
    def __init__(o, s, z, Y):
        h, _, _, c, _, o.w = s.unpack(z)
        y, F, P = s.trace(z)
        x, k = np.exp(Y), np.arange(s.K + 1)
        G = np.zeros((len(Y), s.M), complex)
        i, j = Y < y[0], Y > y[-1]
        d = -np.expm1(Y[j])
        mu = s.par(z[-2])[1]
        G[i] = (x[i, None]**k) @ s.cone(h, z[-2], o.w, raw=True)
        G[j] = (d[:, None]**k) @ s.centre(c, z[-2], o.w, raw=True) * d[:, None]**mu
        m = ~(i | j)
        f = CubicHermiteSpline(y, np.concatenate([F.real, F.imag], 1), np.concatenate([P.real, P.imag], 1))(Y[m])
        G[m] = f[:, :s.M] + 1j * f[:, s.M:]
        o.phi = np.unwrap(np.angle(G[:, 0]))
        o.a = G * np.exp(-1j * np.outer(o.phi, s.k)) / o.w**(1 / 3)


def predict(sh, c):
    M = min(o.a.shape[1] for o in sh)
    w = sum(ci * o.w for ci, o in zip(c, sh))
    ph = sum(ci * (o.phi - o.phi[-1]) for ci, o in zip(c, sh))  # the phase condition fixes the phase at the centre
    return w, sum(ci * o.a[:, :M] for ci, o in zip(c, sh)) * np.exp(1j * np.outer(ph, 2 * np.arange(M) + 1)) * w**(1 / 3)


def build(s0, z0, w, F, Y, S, ns):
    """state for the prediction F(Y) at frequency w on S segments with the node distribution of s0"""
    u = np.interp(np.linspace(0, 1, S), np.linspace(0, 1, s0.S), s0.nodes)
    x0, dc = s0.x0 * z0[-1] / w, s0.dc * z0[-1] / w
    if u[0] > np.log(3 * x0):
        u = np.concatenate([[np.log(2 * x0)], u])
    s = Shooting(s0.fam, F.shape[1], u, ns, x0, dc, s0.K)
    f = CubicSpline(Y, F)
    h = F[0] - (F[1] - F[0]) / np.expm1(Y[1] - Y[0])
    return s, s.pack(h, f(u), f(u, 1), F[-1] / (-np.expm1(Y[-1]))**s0.par(z0[-2])[1], z0[-2], w)


def damped(s, z, fixed=-2, it=200, seconds=60, tol=1e-8, lmin=1e-6):
    """damped Newton with the natural monotonicity test (Deuflhard)"""
    t0 = time.time()
    W = s.weights(z)
    row = np.zeros(s.n)
    row[fixed] = 1
    rhs, lam, old, r = z[fixed], .05, None, s.res(z)
    nrm = lambda d: np.sqrt(np.dot(d * W, d))
    for i in range(it):
        s.jac(z)
        d = s.lin(r, z[s.ip], row @ z - rhs, row)
        nd = nrm(d)
        if nd < tol:
            return z
        if old is not None:
            lam = min(1., nrm(old[0]) * nrm(old[1]) / max(nrm(old[1] - d) * nd, 1e-300) * lam)
        lam = max(lam, 4 * lmin)
        while True:
            zn = z - lam * d
            rn = s.res(zn)
            if np.isfinite(rn).all():
                db = s.lin(rn, zn[s.ip], row @ zn - rhs, row)
                if nrm(db) < (1 - lam / 4) * nd:
                    break
                lam = min(.5 * nd * lam**2 / max(nrm(db - (1 - lam) * d), 1e-300), lam / 2)
            else:
                lam /= 4
            if lam < lmin:
                return None
        z, r, old = zn, rn, (d, db)
        if lam == 1 and nrm(db) < tol:
            return z
        if time.time() - t0 > seconds:
            return None


def march(kap, out, k, kmax, sec, files, ns=50):
    t0 = time.time()
    Y = np.concatenate([np.linspace(np.log(3e-4), -.02, 14000), -np.geomspace(.0199, 1e-5, 800)])
    S = []
    for p in files:
        s, z, _ = load(p)
        z = at_kappa(s, z, kap)
        S.append((s, z, Shape(s, z, Y)))
        print("%s: w %.5f at kappa %.4f" % (p, z[-1], kap), flush=True)
    while k <= kmax and time.time() - t0 < sec:
        a = None
        for c in ([-1, 2], [1, -3, 3])[:len(S) - 1]:
            w, F = predict([u[2] for u in S[-len(c):]], c)
            for dens in (2.3, 3.5):
                s0, z0 = S[-1][:2]
                s, z = build(s0, z0, w, F, Y, int(dens * w), ns)
                a = damped(s, z)
                if a is not None:
                    break
            if a is not None:
                break
        if a is None:
            print("cycle %d: no convergence from the prediction w %.4f" % (k, w))
            return
        print("cycle %d: w %.5f (predicted %.5f), %d segments, jumps on a finer grid %.1e (%.0fs)" % (k, a[-1], w, s.S, np.abs(s.res(a, 2)).max(), time.time() - t0), flush=True)
        save("%s_%02d.txt" % (out, k), s, a, np.zeros(1))
        S.append((s, a, Shape(s, a, Y)))
        k += 1


def climb(name, out, sec, dq=1., dsm=.3):
    s, z, _ = load(name)
    s.jac(z)
    t = s.unit_tangent(z)
    t *= np.sign(t[-2]) * dq
    t0, L, hist, ds, best, P = time.time(), 0., [(0., z)], .02, z[-2], [(z[-1], z[-2])]
    while time.time() - t0 < sec and ds > 1e-5:
        W = s.weights(z)
        row = t * W
        q = hist[-4:]
        X = [p[0] for p in q]
        g = z + ds * t if len(hist) < 3 else sum(np.prod([(L + ds - X[j]) / (X[i] - X[j]) for j in range(len(X)) if j != i]) * p[1] for i, p in enumerate(q))
        zn = s.newton(g, row, row @ z + ds, it=6)
        if zn is None:
            ds *= .5
            continue
        e = s.tangent(zn, row)
        tn = e / np.sqrt(np.dot(e * W, e))
        c = np.dot(tn * W, t)
        if abs(c) < .7 and ds > 1e-3:
            ds *= .5
            continue
        err = np.sqrt(np.dot((zn - g)**2, W))
        L += np.sqrt(np.dot((zn - z)**2, W))
        z, t = zn, tn * np.sign(c)
        hist = (hist + [(L, z)])[-5:]
        ds = min(dsm, ds * (1.5 if err < .02 * ds else 1.2 if err < .1 * ds else .75 if err > .4 * ds else 1))
        P.append((z[-1], z[-2]))
        if z[-2] > best:
            best = z[-2]
            save(out + "_high.txt", s, z, t)
    np.savetxt(out + "_curve.txt", P, "%.6f %.7f")
    save(out + "_end.txt", s, z, t)
    print("largest kappa %.6f; end w %.4f kappa %.6f; %d points" % (best, z[-1], z[-2], len(P)))


if __name__ == "__main__":
    a = sys.argv
    if a[1] == "march":
        march(float(a[2]), a[3], int(a[4]), int(a[5]), float(a[6]), a[7:9], int(a[9]) if len(a) > 9 else 50)
    else:
        climb(a[2], a[3], float(a[4]), float(a[5]) if len(a) > 5 else 1.)
