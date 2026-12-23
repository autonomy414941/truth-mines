"""Newton homotopy from an approximate profile: res(Z) = (1-s) res(Z0) is followed by arclength from s = 0 towards s = 1 (exact profile).
homotopy.py START.txt SECONDS OUT.txt FREE [DIR]      FREE = q (w fixed) or w (q fixed)"""
from exact_profiles import *


def run(s, z, limit, out, free, sg=1, verbose=True):
    t0 = time.time()
    iq = -2 if free == "q" else -1
    r0 = s.res(z)
    ph0 = z[s.ip]
    if verbose:
        print("start q=%.5f w=%.5f M=%d S=%d jump %.1e" % (z[-2], z[-1], s.M, s.S, np.abs(r0).max()), flush=True)
    full = lambda Y: np.concatenate([Y[:s.N], [Y[-2] if iq == -2 else z[-2], Y[-2] if iq == -1 else z[-1]]])

    def lin(r, ph, ar, row):
        X = solve_banded(s.klu, s.ab, np.column_stack([r + s.u * ph, s.C[:, iq], r0]), check_finite=False)
        G = np.array([[X[s.ip, 1], X[s.ip, 2]], [row[:s.N] @ X[:, 1] - row[-2], row[:s.N] @ X[:, 2] - row[-1]]])
        y = np.linalg.solve(G, np.array([X[s.ip, 0] - ph, row[:s.N] @ X[:, 0] - ar]))
        return np.concatenate([X[:, 0] - X[:, 1:] @ y, y])
    W = s.weights(z).copy()
    W[-2:] = [1. if iq == -2 else .02, 1.]
    Y = np.concatenate([z[:s.N], [z[iq], 0.]])
    s.jac(z)
    row = np.zeros(s.n)
    row[-1] = 1
    t = lin(np.zeros(s.N), 0., 1., row)
    t *= sg / np.sqrt(np.dot(t * W, t))
    ds, L, hist, n, last, best = 1e-3, 0., [(0., Y)], 0, 0., 0.
    while time.time() - t0 < limit:
        row = t * W
        if len(hist) < 3:
            g = Y + ds * t
        else:
            q = hist[-4:]
            X = np.array([p[0] for p in q])
            g = sum(np.prod([(L + ds - X[j]) / (X[i] - X[j]) for j in range(len(X)) if j != i]) * p[1] for i, p in enumerate(q))
        y, ok = g.copy(), False
        for it in range(6):
            r = s.res(full(y)) - (1 - y[-1]) * r0
            if not np.isfinite(r).all():
                break
            s.jac(full(y))
            d = lin(r, y[s.ip] - ph0, row @ (y - Y) - ds, row)
            st = np.sqrt(np.dot(d * W, d))
            if not np.isfinite(st) or st > 1:
                break
            y -= d
            if st < 1e-7:
                ok = True
                break
        if not ok:
            ds *= .5
            if ds < 1e-3:
                hist = [(L, Y)]
            if ds < 1e-8:
                print("stuck at s=%.5f" % Y[-1])
                return None
            continue
        tn = lin(np.zeros(s.N), 0., 1., row)
        tn /= np.sqrt(np.dot(tn * W, tn))
        c = np.dot(tn * W, t)
        if abs(c) < .7 and ds > 1e-5:
            ds *= .5
            continue
        err = np.sqrt(np.dot((y - g)**2, W))
        L += ds
        Y, t = y, tn * np.sign(c)
        hist = (hist + [(L, Y)])[-5:]
        n += 1
        ds = min(.3, ds * (1.5 if err < .03 * ds else 1.2 if err < .1 * ds else .75 if err > .4 * ds else 1))
        best = max(best, Y[-1])
        if verbose and time.time() - t0 - last > 10:
            last = time.time() - t0
            print("  s=%.4f (max %.4f) %s=%.5f path %.2f ds %.1e n=%d gain %.0e (%.0fs)" % (Y[-1], best, free, Y[-2], L, ds, n, np.abs(s.T).max(), last), flush=True)
        if Y[-1] >= 1:  # interpolate the path at s = 1 and solve there
            q = hist[-4:]
            X = np.array([p[1][-1] for p in q])
            y = sum(np.prod([(1 - X[j]) / (X[i] - X[j]) for j in range(len(X)) if j != i]) * p[1] for i, p in enumerate(q)) if np.all(np.diff(X) > 0) else Y.copy()
            row = np.zeros(s.n)
            row[-1] = 1
            for it in range(15):
                r = s.res(full(y)) - (1 - y[-1]) * r0
                if not np.isfinite(r).all():
                    break
                s.jac(full(y))
                d = lin(r, y[s.ip] - ph0, y[-1] - 1, row)
                st = np.sqrt(np.dot(d * W, d))
                y -= min(1, .05 / st) * d
                if st < 1e-8:
                    z2 = full(y)
                    print("EXACT: q=%.6f w=%.6f, jump %.1e (finer grid %.1e), path length %.2f, %d steps, distance from the start %.2f (%.0fs)" % (z2[-2], z2[-1], np.abs(s.res(z2)).max(), np.abs(s.res(z2, 2)).max(), L, n, np.sqrt(np.dot((z2 - z)**2, s.weights(z))), time.time() - t0), flush=True)
                    save(out, s, z2, s.unit_tangent(z2))
                    return z2
            print("s = 1 crossed at %s=%.5f, but Newton failed there" % (free, y[-2]))
            np.savez(out.replace(".txt", "_near.npy"), Y=y)
            return None
    print("time over: s=%.4f max %.4f %s=%.5f n=%d" % (Y[-1], best, free, Y[-2], n))
    return None


if __name__ == "__main__":
    s, z, _ = load(sys.argv[1])
    run(s, z, float(sys.argv[2]), sys.argv[3], sys.argv[4], float(sys.argv[5]) if len(sys.argv) > 5 else 1)
