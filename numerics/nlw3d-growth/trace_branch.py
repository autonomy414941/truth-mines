"""Pseudo-arclength continuation of exact profiles.
trace_branch.py START.txt SECONDS OUT DIRECTION [DSMAX] [Mmin] [Mmax]    DIRECTION: +1/-1 = w increasing/decreasing at the start, 0 = stored tangent
Writes OUT.txt (last point), OUT_low.txt / OUT_high.txt (smallest / largest q so far) and OUT_curve.txt (w, q, harmonics, segments, jumps on a finer grid)."""
from exact_profiles import *


def main():
    start, limit, out, sg = sys.argv[1], float(sys.argv[2]), sys.argv[3], float(sys.argv[4])
    dsm = float(sys.argv[5]) if len(sys.argv) > 5 else .4
    Mmin = int(sys.argv[6]) if len(sys.argv) > 6 else 8
    Mmax = int(sys.argv[7]) if len(sys.argv) > 7 else 30
    t0 = time.time()
    s, z, t_in = load(start)

    def settle(s, z):
        for j in (-1, -2):
            row = np.zeros(s.n)
            row[j] = 1
            r = s.newton(z, row, z[j], it=14)
            if r is not None:
                return r
        return None

    def orient(n, tn, zn, s, t):  # sign from the parts that do not depend on the grid
        m = min(n.M, s.M)
        i = lambda o: np.concatenate([np.arange(m), o.M + np.arange(m)])
        a, b = n.N - 2 * n.M, s.N - 2 * s.M
        return np.sign(np.dot(tn[i(n)], t[i(s)]) + np.dot(tn[a + i(n)], t[b + i(s)]) + tn[-2] * t[-2] + .02 * tn[-1] * t[-1])

    def adapt(s, z, t, force=False):
        a, b = s.tails(z)
        M = s.M
        if a > 2e-5 or b > 5e-4:
            M = min(M + 2, Mmax)
        elif a < 1e-7 and b < 5e-6:
            M = max(M - 2, Mmin)
        x0, dc = s.series_starts(z)
        n, zn = s.regrid(z, M, 1.1)
        if not force and M == s.M and abs(n.S - s.S) < 2 and x0 > .8 * s.x0 and dc > .8 * s.dc:
            return s, z, t, False
        for den in (1.1, .8, .6):
            if den < 1.1:
                n, zn = s.regrid(z, M, den)
            zz = settle(n, zn)
            if zz is not None and abs(zz[-1] - z[-1]) < .05 and abs(zz[-2] - z[-2]) < .02:
                tt = n.unit_tangent(zz)
                return n, zz, tt * orient(n, tt, zz, s, t), True
        return s, z, t, False

    z = settle(s, z)
    if z is None:
        sys.exit("start failed")
    t = s.unit_tangent(z)
    t *= np.sign(sg) * np.sign(t[-1]) if sg else np.sign(np.dot(t * s.weights(z), t_in))
    s, z, t, _ = adapt(s, z, t, True)
    L, hist, ds, n, last, bad = 0., [(0., z)], .02, 0, 0., 0
    lo, hi = 1e9, -1e9
    curve = open(out + "_curve.txt", "w")
    while time.time() - t0 < limit:
        W = s.weights(z)
        row = t * W
        if len(hist) < 3:
            g = z + ds * t
        else:
            q = hist[-4:]
            X = np.array([p[0] for p in q])
            g = sum(np.prod([(L + ds - X[j]) / (X[i] - X[j]) for j in range(len(X)) if j != i]) * p[1] for i, p in enumerate(q))
        zn = s.newton(g, row, row @ z + ds, it=6)
        if zn is None:
            ds *= .5
            bad += 1
            if bad == 4:
                hist = [(L, z)]
            if ds < 1e-6:
                print("stuck at w=%.5f q=%.6f" % (z[-1], z[-2]))
                break
            continue
        e = s.tangent(zn, row)
        tn = e / np.sqrt(np.dot(e * W, e))
        c = np.dot(tn * W, t)
        err = np.sqrt(np.dot((zn - g)**2, W))
        if abs(c) < .7 and ds > 1e-3:
            ds *= .5
            continue
        bad = 0
        L += np.sqrt(np.dot((zn - z)**2, W))
        z, t = zn, tn * np.sign(c)
        hist = (hist + [(L, z)])[-5:]
        n += 1
        ds = min(dsm, ds * (1.5 if err < .02 * ds else 1.2 if err < .1 * ds else .75 if err > .4 * ds else 1))
        if n % 5 == 0:
            s, z, t, ch = adapt(s, z, t)
            if ch:
                hist = [(L, z)]
                ds *= .7
        if z[-2] < lo:
            lo = z[-2]
            save(out + "_low.txt", s, z, t)
        if z[-2] > hi:
            hi = z[-2]
            save(out + "_high.txt", s, z, t)
        jump = np.abs(s.res(z, 2)).max() if n % 5 == 0 else 0
        curve.write("%.6f %.7f %d %d %.1e\n" % (z[-1], z[-2], s.M, s.S, jump))
        curve.flush()
        if time.time() - last > 12:
            last = time.time()
            a, b = s.tails(z)
            print("w=%.4f q=%.6f | M=%d S=%d x0=%.4f dc=%.4f tails %.0e %.0e tangent %.0e gain %.0e finer grid %.0e ds %.3f n=%d (%.0fs)" % (z[-1], z[-2], s.M, s.S, s.x0, s.dc, a, b, s.terr, np.abs(s.T).max(), np.abs(s.res(z, 2)).max(), ds, n, last - t0), flush=True)
            save(out + ".txt", s, z, t)
    save(out + ".txt", s, z, t)
    print("end: w=%.6f q=%.7f after %d steps; q between %.6f and %.6f" % (z[-1], z[-2], n, lo, hi))


main()
