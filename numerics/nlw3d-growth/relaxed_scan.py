"""At fixed kappa and w the relaxed profiles form a curve. This program follows it from a given one in both directions and lists the local minima of the defect D.
  relaxed_scan.py FILE SECONDS [LARGEST_STEP] [OUT]     OUT: the profile with the smallest defect"""
from relaxed import *


def scan(s, z, seconds, largest, sign):
    """arclength continuation; points (arclength, D, |F(0)|, unknowns)"""
    N, t0 = s.N, time.time()
    e = [np.eye(1, s.n, N)[0], np.eye(1, s.n, N + 1)[0]]
    s.jac(z)
    t = s.basis(s.weights(z), [0, 1])[0] * sign
    size = lambda z: np.linalg.norm(z[:2 * s.M])
    L, ds, old, R = 0., .01, [(0., z)], [(0., defect(s, z), size(z), z)]
    while time.time() - t0 < seconds:
        W = s.weights(z)
        row, X = t * W, [p[0] for p in old]
        if len(old) < 3:
            g = z + ds * t
        else:  # extrapolation through the last points
            g = sum(np.prod([(L + ds - X[j]) / (X[i] - X[j]) for j in range(len(X)) if j != i]) * p[1] for i, p in enumerate(old))
        zn = s.newton(g, e + [row], [z[N], z[N + 1], row @ z + ds], it=6)
        if zn is None:
            ds /= 2
            if ds < 1e-5:
                print("   stuck at arclength %.3f" % (L * sign))
                break
            continue
        s.jac(zn)
        tn = s.basis(W, [0, 1])[0]
        c = np.dot(tn * W, t)
        if abs(c) < .8 and ds > 1e-3:
            ds /= 2
            continue
        err = np.sqrt(np.dot((zn - g)**2, W))
        L += np.sqrt(np.dot((zn - z)**2, W))
        z, t = zn, tn * np.sign(c)
        old = (old + [(L, z)])[-4:]
        ds = min(largest, ds * (1.5 if err < .02 * ds else 1.2 if err < .1 * ds else .75 if err > .4 * ds else 1))
        R.append((L * sign, defect(s, z), size(z), z))
        if not 1e-2 < size(z) < 20:
            print("   stopped, |F(0)| = %.3g" % size(z))
            break
    return R


if __name__ == "__main__":
    s, z = rload(sys.argv[1])
    sec, largest = float(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else .2
    print("kappa %.4f w %.3f, start D %.4f |F(0)| %.3f" % (z[s.N], z[s.N + 1], defect(s, z), np.linalg.norm(z[:2 * s.M])))
    R = scan(s, z, sec / 2, largest, -1)[:0:-1] + scan(s, z, sec / 2, largest, 1)
    D = np.array([r[1] for r in R])
    print("length %.2f, %d points, D from %.4f to %.4f, |F(0)| from %.3f to %.3f" % (R[-1][0] - R[0][0], len(R), D.min(), D.max(), min(r[2] for r in R), max(r[2] for r in R)))
    for i in range(1, len(R) - 1):
        if D[i] < D[i - 1] and D[i] <= D[i + 1]:
            print("   local minimum D %.4f at arclength %.3f, |F(0)| %.3f" % (D[i], R[i][0], R[i][2]))
    if len(sys.argv) > 4:
        save(sys.argv[4], s, R[int(D.argmin())][3], np.zeros(1))
