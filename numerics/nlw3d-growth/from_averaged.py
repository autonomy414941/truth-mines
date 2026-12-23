"""Starting guess for an exact profile from a smooth averaged one-phase flow: F = A(x) Y(Phi(x) + w tau), Y'' = -Y^7 rescaled to period 2 pi,
Phi' = -w u/x, A^6 = s^2 w^2 u (1-u)/(x g). from_averaged.py KAP W HARMONICS STEPS OUT.txt   (KAP near a value printed by averaged_profiles.py)"""
from exact_profiles import *
kap, w, M, ns, out = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
sys.argv = sys.argv[:1]
import averaged_profiles as av
from scipy.integrate import solve_ivp


def flow(k, t=.1):
    """u(x) on a fine grid of ln x: regular flow from the centre, analytic piece across the sonic point, then towards the light cone"""
    xs, b, nu, nx, D = av.slopes(k)
    co = av.series(k, (nu - np.sqrt(D)) / (2 * b), xs, 26)
    rhs = lambda y, u: av.num(np.exp(y), u, k) / av.den(u) * np.exp(y)
    s0 = 1e-4
    a = solve_ivp(rhs, (np.log1p(-s0), np.log(xs * (1 + t))), [.5 - (1 - k) / 2 / (1 + av.e / 3) * s0], rtol=1e-10, atol=1e-12, dense_output=True)
    z = solve_ivp(rhs, (np.log(xs * (1 - t)), np.log(1e-5)), [np.polyval(co[::-1], -t)], rtol=1e-10, atol=1e-12, dense_output=True)
    y = np.linspace(np.log(1e-5), np.log1p(-s0), 40001)
    x = np.exp(y)
    l1, l2 = np.log(xs * (1 - t)), np.log(xs * (1 + t))
    u = np.where(y > l2, a.sol(np.clip(y, l2, np.log1p(-s0)))[0], np.where(y < l1, z.sol(np.clip(y, np.log(1e-5), l1))[0], np.polyval(co[::-1], np.clip(x / xs - 1, -t, t))))
    print("averaged flow kap=%.4f: mismatch at the sonic point %.1e" % (k, a.y[0, -1] - np.polyval(co[::-1], t)))
    return y, u


y, u = flow(kap)
x = np.exp(y)
# periodic solution of Y'' = -s^2 Y^7 with amplitude 1 and period 2 pi
q = solve_ivp(lambda t, v: [v[1], -v[0]**7], (0, 12), [1., 0.], rtol=1e-12, atol=1e-13, events=lambda t, v: v[1], dense_output=True)
half = [t for t in q.t_events[0] if t > 1][0]
s = half / np.pi
ph = np.pi * np.arange(512) / 512
Y = q.sol(s * ph)[0]
k = 2 * np.arange(M) + 1
cn = np.array([(Y * np.exp(-1j * n * ph)).mean() for n in k])
Phi = -w * (np.concatenate([[0.], np.cumsum((u[1:] + u[:-1]) / 2 * np.diff(y))]) + u[0])
A = (s * s * w * w * u * (1 - u) / (x * 16 * (1 - x)**-6))**(1 / 6)
lnA = np.gradient(np.log(A), y)
F = A[:, None] * cn * np.exp(1j * np.outer(Phi, k))
P = (lnA[:, None] - 1j * w * np.outer(u, k)) * F
H = F / (1 - x)[:, None]
rate = .3 + np.sqrt((np.abs(np.gradient(H, y, axis=0))**2 * k**2).sum(1) / (np.abs(H)**2).sum(1))
c = np.concatenate([[0], np.cumsum((rate[1:] + rate[:-1]) / 2 * np.diff(y))])
i0 = np.searchsorted(y, np.log(.004))
S = int(np.ceil((c[-1] - c[i0]) / 1.1))
probe = Shooting("kappa", M, np.array([-1.]), ns, .004, .02)
z = np.concatenate([np.zeros(probe.N), [kap, w]])
z[:2 * M] = np.concatenate([H[0].real, H[0].imag])
z[probe.N - 2 * M:probe.N] = np.concatenate([H[-1].real, H[-1].imag])
x0, dc = probe.series_starts(z)
nd = np.interp(np.linspace(c[i0], c[-1], S + 2)[1:-1], c, y)
nd = nd[(nd > np.log(1.5 * x0)) & (nd < np.log1p(-1.5 * dc))]
j = np.searchsorted(y, nd)
o = Shooting("kappa", M, y[j], ns, x0, dc)
ro = np.exp(-1j * k * np.angle(H[-1, 0]))
z = o.pack(H[0] * ro, F[j] * ro, P[j] * ro, H[-1] * ro, kap, w)
print("start: kap=%.4f w=%.3f M=%d S=%d x0=%.4f dc=%.4f, jumps %.1e" % (kap, w, M, o.S, x0, dc, np.abs(o.res(z)).max()))
save(out, o, z, 0 * z)
