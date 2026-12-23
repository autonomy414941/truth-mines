"""averages.py PROFILE.txt...: tau-averages of an exact profile of the kappa family and the place where its core flow becomes sonic.
A = <F_x^2>, D = <F_x F_tau>, E = <F_tau^2>, G = g <F^8>. Exact identities: x A' + 2 kap A = g (G/g)'/4 and x D' + kap D = -E'/2; for high frequency
G = -(x A + D). With R = G/(x A) and theta = 1 (one phase) the averaged system is singular where R^2 - 8 R + 1 = 0, R = 4 + sqrt 15 = 7.873, and a smooth
passage needs x g'/g = -(1/R + kap (7/R - 1/R^2)) there; so x_s > 0 requires kap < -R/(7R-1) = -0.1455 for every weight g that is smooth at x = 0."""
from exact_profiles import *
R0 = 4 + np.sqrt(15)
print("critical kap = %.5f" % (-R0 / (7 * R0 - 1)))
for f in sys.argv[1:]:
    s, z, _ = load(f)
    y, F, P = s.trace(z)
    kap, w = z[-2], z[-1]
    x = np.exp(y)
    n = s.k * w
    A = 2 * (np.abs(P / x[:, None])**2).sum(1)
    D = 2 * np.real(np.conj(P / x[:, None]) * 1j * n * F).sum(1)
    E = 2 * (np.abs(n * F)**2).sum(1)
    v = 2 * (F @ s.E.T).real
    g = 16 * (1 - x)**-6
    G = g * (v**8).mean(1)
    d = lambda a: np.gradient(a, x)
    i = (x > .02) & (x < .9)
    e1 = np.abs(x * d(A) + 2 * kap * A - g * d(G / g) / 4)[i].max() / np.abs(2 * kap * A)[i].max()
    e3 = np.abs(x * d(D) + kap * D + d(E) / 2)[i].max() / np.abs(kap * D)[i].max()
    R = -(x * A + D) / (x * A)
    th = np.abs(D) / np.sqrt(A * E)
    j = np.where((R[:-1] - R0) * (R[1:] - R0) <= 0)[0]
    a = -(1 / R0 + kap * (7 / R0 - 1 / R0**2))
    xs = a / (6 + a)
    m = (1 + np.sqrt(1 - 4 / 64)) / 2
    xo = 1 - 1 / (m - kap * (2 * m - 1) / 6)
    print("%s kap=%.5f w=%.4f: identities hold to %.0e, %.0e; sonic value R = 7.873 crossed at x = %s; predicted %.4f (withdrawn formula: %.4f)" % (f, kap, w, e1, e3, np.round(x[j], 4), xs, xo))
    k = np.searchsorted(x, [.02, .04, .06, .08, .1, .12, .15, .2, .3, .5, .8])
    print("   x      " + " ".join("%7.3f" % a for a in x[k]) + "\n   R      " + " ".join("%7.2f" % a for a in R[k]) + "\n   |D|/sqrt(AE)" + " ".join("%7.3f" % a for a in th[k]))
