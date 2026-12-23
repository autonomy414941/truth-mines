"""Compares an exact profile with the averaged one-phase flows.
S(x) = <F_+^2>^(1/2) / (x <F_x^2>^(1/2)) with F_+ = (x d_x + d_tau) F. The averaged equations give one ordinary differential equation for S. It is solved from the centre
(core flow) and from the light cone (outer flow); a profile that follows the outer flow and then the core flow has a thin layer in between.
  compare_averaged.py PROFILE [ROWS]"""
from exact_profiles import *
from scipy.integrate import solve_ivp


def averaged(S0, y0, y1, kap, e, stop):
    rhs = lambda y, S: S * (S + 1) * ((S - 1) * (1 + e * np.exp(y) / (1 - np.exp(y) + 1e-300)) - 6 * (1 - kap)) / (-S**2 + 8 * S - 1)
    ev = lambda y, S: S[0] - stop
    ev.terminal = True
    return solve_ivp(rhs, (y0, y1), [S0], rtol=1e-10, atol=1e-12, events=ev, dense_output=True)


if __name__ == "__main__":
    s, z, _ = load(sys.argv[1])
    rows = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    keep = []
    s.res(z, 1, keep)
    h, F, P, c, q, w = s.unpack(z)
    y, F, P = keep[0]
    i = np.argsort(y)
    y, F, P = y[i], F[i], P[i]
    kap, _, _, _, e = s.par(q)
    x = np.exp(y)
    m = lambda a, b: 2 * (a * b.conj()).sum(-1).real
    Fx, Fp = P / x[:, None], P + 1j * s.k * w * F
    A, B = m(Fx, Fx), m(Fp, Fp)
    S, th = np.sqrt(B / A) / x, -m(Fx, Fp) / np.sqrt(A * B)
    d = 1e-4
    core = averaged(1. if e == 0 else 1 + 6 * (1 - kap) / (3 + e) * d, 0. if e == 0 else np.log1p(-d), np.log(1e-3), kap, e, 7.85)
    out = averaged(S[0], y[0], -1e-9, kap, e, 7.9)
    print("kappa %.5f w %.4f; core flow reaches S = %.2f at x = %.4f; outer flow reaches S = %.2f at x = %.4f" % (kap, w, core.y[0, -1], np.exp(core.t[-1]), out.y[0, -1], np.exp(out.t[-1])))
    print("     x        S      core flow  outer flow  phase correlation")
    for v in np.linspace(y[0], y[-1], rows):
        j = min(np.searchsorted(y, v), len(y) - 1)
        a = "%8.3f" % core.sol(y[j])[0] if core.t[-1] < y[j] < core.t[0] else "    -   "
        b = "%8.3f" % out.sol(y[j])[0] if y[j] < out.t[-1] else "    -   "
        print("%8.4f %8.3f   %s   %s   %.4f" % (x[j], S[j], a, b, th[j]))
