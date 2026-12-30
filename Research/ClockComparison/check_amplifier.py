"""Independent pointwise checks of the vacuum calculation in amplifier.tex.

Uses the coordinate Ricci formula with differentiated Christoffel symbols.
No PDE solver or formal verification is implied.
"""
import numpy as np
from numpy import einsum as es
from numpy.linalg import inv
from scipy.integrate import quad

rng = np.random.default_rng(729150)
u, v, x = 0, 1, slice(2, 4)


def jets(light=True):
    shapes = ((4, 4), (4, 4, 4), (4, 4, 4, 4))
    out = []
    for i, shape in enumerate(shapes):
        f = rng.normal(size=shape)*.1
        f = f + f.swapaxes(-1, -2)
        if i == 2:
            f += f.copy().swapaxes(0, 1)
        if light:
            f[..., v, :] = f[..., :, v] = 0.
        out.append(f)
    return tuple(out)


def pp():
    g, d, h = jets()
    g[u, v] = g[v, u] = -1
    g[x, :] = g[:, x] = 0
    g[x, x] = np.eye(2)
    d[..., x, :] = d[..., :, x] = 0
    h[..., x, :] = h[..., :, x] = 0
    d[v] = h[v] = h[:, v] = 0
    return g, d, h


def ric(g, d, h, extra=False):
    gi = inv(g)
    di = -es('ac,icd,db->iab', gi, d, gi)
    low = (d.transpose(2, 0, 1)+d.transpose(2, 1, 0)-d)/2
    dl = (h.transpose(0, 3, 1, 2)+h.transpose(0, 3, 2, 1)-h)/2
    conn = es('ab,bij->aij', gi, low)
    dc = es('lab,bij->laij', di, low)+es('ab,lbij->laij', gi, dl)
    r = es('aamn->mn', dc)-es('nama->mn', dc)
    r += es('aab,bmn->mn', conn, conn)-es('anb,bma->mn', conn, conn)
    if extra:
        vec = es('ij,aij->a', gi, conn)
        dv = es('lij,aij->la', di, conn)+es('ij,laij->la', gi, dc)
        return 2*r, gi, di, conn, vec, dv
    return 2*r


def linear(base, var):
    g, d, _ = base
    k, a, b = var
    H, Hx = g[u, u], d[x, u, u]
    T = es('abii->ab', b[:, :, x, x])
    dt = es('aii->a', a[:, x, x])
    divb = es('aii->a', b[:, x, u, x])
    divD = es('aiij->aj', b[:, x, x, x])
    P = np.zeros_like(g)
    P[v, v] = -T[v, v]
    P[v, x] = divD[v]-b[v, v, u, x]-T[v, x]
    P[v, u] = divb[v]-b[v, v, u, u]-T[u, v]
    P[x, x] = np.eye(2)*(np.trace(divD[x])-np.trace(T[x, x]))
    M = b[x, v, u, x]
    P[x, x] += 2*b[u, v, x, x]+H*b[v, v, x, x]-M-M.T
    P[u, x] = divD[u]+b[u, v, u, x]-T[u, x]+divb[x]-b[v, x, u, u]
    P[u, x] += H*b[v, v, u, x]-es('iij->j', b[x, x, u, x])
    P[u, x] += a[v, x, x]@Hx-.5*dt[v]*Hx
    P[u, u] = (2*divb[u]-np.trace(b[x, x, u, u])+H*b[v, v, u, u]-T[u, u]
               +es('iij,j->', a[x, x, x], Hx)+es('ij,ij->', k[x, x], base[2][x, x, u, u])
               +a[v, u, x]@Hx-.5*(d[u, u, u]*dt[v]+dt[x]@Hx))
    P[x, u], P[x, v], P[u, v] = P[u, x], P[v, x], P[v, u]
    return P


def test_symbols():
    for _ in range(300):
        base, var = pp(), jets()
        truth = ric(*[a+1j*1.e-18*b for a, b in zip(base, var)]).imag*1.e18
        assert np.max(abs(truth-linear(base, var))) < 1.e-12
        # Test the reduced equation for arbitrary V and general jets.
        g, d, h = [a+b for a, b in zip(base, jets(False))]
        P, gi, di, G, J, Jd = ric(g, d, h, True)
        V = rng.normal(size=4)
        rhs = -es('ac,acij,i,j', gi, h, V, V)+es('a,aij,i,j', J, d, V, V)
        rhs += 2*(V@g)@(V@Jd)
        rhs -= 2*es('b,bac,l,lac', V@g, G, V, di)
        rhs += 2*es('bd,ac,bai,dcj,i,j', g, gi, G, G, V, V)
        assert abs(V@P@V-rhs) < 2.e-10*(1+abs(rhs))
        # All two-u terms at arbitrary G, F and b.
        g, d, h = [a+b for a, b in zip(base, var)]
        d[1:] = h[1:] = h[:, 1:] = 0
        P = ric(g, d, h)
        invG = inv(g[x, x])
        M = invG@d[u, x, x]
        P[u, u] += np.trace(invG@h[u, u, x, x])-.5*np.trace(M@M)
        assert np.max(abs(P)) < 1.e-11
    print("300 random jets each for the linearization, reduced identity and two-u terms")


def random_profile(only_F=False):
    p = list(zip(jets(), jets(), jets()))
    p = tuple(np.array(a)*.35 for a in p)
    if only_F:
        for k in p:
            k[..., 1:, :] = k[..., :, 1:] = 0.
    return p


def rapid(profile, phase):
    a = np.cos(phase)
    b = np.sin(phase)
    slow, fast, fast2 = [], [], []
    for j in profile:
        slow.append(j[0]+a*j[1]+b*j[2])
        fast.append(a*j[2]-b*j[1])
        fast2.append(-a*j[1]-b*j[2])
    gg, d, h = (np.zeros_like(t) for t in slow)
    d[u] = fast[0]
    h[u] += fast[1]
    h[:, u] += fast[1]
    q = np.zeros_like(h)
    q[u, u] = fast2[0]
    return slow, (gg, d, h), (gg, np.zeros_like(d), q)


def coefficients(base, profiles, phase, j):
    # Circle extraction of Laurent coefficients in the wavelength.
    arr = [[np.zeros_like(t) for t in base] for _ in range(len(profiles)+2)]
    arr[1] = [t.copy() for t in base]
    for k, profile in enumerate(profiles):
        for m, jet in enumerate(rapid(profile, phase)):
            for r in range(3):
                arr[k+2-m][r] += jet[r]
    vals = []
    pts = .29*np.exp(2j*np.pi*np.arange(20)/20)
    for z in pts:
        vals.append(ric(*(np.polynomial.polynomial.polyval(z, a)/z for a in zip(*arr))))
    return es('la,aij->lij', pts[None, :]**(-np.arange(j-1, j+1)[:, None]), np.array(vals)).real/20


def test_hierarchy():
    eps = 2.e-9
    for j in range(1, 5):
        for _ in range(4):
            base = pp()
            data = [random_profile() for _ in range(j+2)]
            mean_jump = jets()
            # Permit arbitrary changes in the means at j, the F oscillations
            # at j and all profiles at higher orders.
            shift = list(data)
            shift[j-1] = tuple(np.stack((a[0]+m, a[1]+f[1], a[2]+f[2]))
                               for m, a, f in zip(mean_jump, data[j-1], random_profile(True)))
            shift[j:] = [random_profile(), random_profile()]
            jump_F = list(data)
            k = list(jets())
            for q in k:
                q[..., 1:, :] = q[..., :, 1:] = 0
            k[1][v] = k[2][v] = k[2][:, v] = 0
            jump_F[j-1] = tuple(np.stack((a[0]+m, a[1], a[2]))
                                for m, a in zip(k, data[j-1]))
            jump_top = list(data)
            jump_top[j] = shift[j]
            dif, pure = [], []
            for phase in 2*np.pi*np.arange(17)/17:
                ref = coefficients(base, data, phase, j)
                below, cur = coefficients(base, shift, phase, j)-ref
                p, q = [rapid(z[j], phase) for z in (data, shift)]
                D11 = rapid(data[0], phase)[2][2][u, u, x, x]
                below[u, u] -= np.trace(mean_jump[0][x, x]@D11)
                below[u, u] += np.trace((q[2][2]-p[2][2])[u, u, x, x])
                assert np.max(abs(below)) < eps
                dif.append(cur)
                prev, cur = coefficients(base, jump_F, phase, j)-ref
                assert np.max(abs(prev)) < eps
                pure.append(cur)
                top = coefficients(base, jump_top, phase, j)[1]-ref[1]
                top -= linear(base, [b-a for a, b in zip(p[1], q[1])])
                top[u, u] = 0
                assert np.max(abs(top)) < eps
            mean_diff = np.mean(dif, axis=0)-linear(base, mean_jump)
            mean_diff[u, u] = 0
            assert np.max(abs(mean_diff)) < eps
            assert np.max(abs(np.mean(pure, axis=0)-linear(base, k))) < eps
        print("profile order", j, "mean, fast, delayed trace and free F dependence checked")


def test_density():
    # beta = sin(pi s), gamma squared = 1 + cos(angle)/2 for quadrature.
    # Only the first polar moment and the integrals of powers matter.
    c = quad(lambda t: (1+.5*np.cos(t))*np.cos(t), 0, 2*np.pi)[0]
    m = quad(lambda t: (1+.5*np.cos(t))**2, 0, 2*np.pi)[0]
    a = quad(lambda s: np.sin(np.pi*s)**2, 0, 1)[0]
    b = quad(lambda s: np.sin(np.pi*s)**4, 0, 1)[0]
    for ang in np.arange(5)*1.23:
        for rad in (.1, .35, .75):
            coeff = quad(lambda t: (1+.5*np.cos(t))*np.log(abs(1-rad*np.exp(1j*(ang-t)))),
                         0, 2*np.pi, epsabs=1.e-12, epsrel=1.e-12)[0]
            assert abs(coeff+c*rad*np.cos(ang)) < 1.e-11
    norm = 2*np.pi/(a*c)
    for N in (1., 10., 100., 1000.):
        L = N**4
        force = norm*N/(np.pi*L)*c*quad(lambda t: np.sin(np.pi*t/L)**2, 0, L)[0]
        cost = m*(norm*N/L)**2*quad(lambda t: np.sin(np.pi*t/L)**4, 0, L)[0]
        assert abs(force/(2*N)-1) < 1.e-12
        assert abs(cost*N*N/(m*norm**2*b)-1) < 1.e-12
        print("transverse force and density squared integral", force, cost)


if __name__ == '__main__':
    test_symbols()
    test_hierarchy()
    test_density()
