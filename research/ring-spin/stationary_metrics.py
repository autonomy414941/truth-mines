"""Stationary metrics in the order time, latitude, radius, angle 1, angle 2.

All calculations use mpmath. Coordinates and units match the source metrics.
The ingoing collar is a numerical local test, with latitude-independent
coordinate changes. The original time section is used on the full end.
"""
from mpmath import mp
from ring_metric import s, x, y, l, n, g, G

mp.dps = 80
ring = s.lambdify((x, y, l, n), g, "mpmath")
minus_G = s.lambdify((y, l, n), -G(y), "mpmath")


def black_ring(lam, nu):
    r_h = -2 / (lam + mp.sqrt(max(mp.mpf(0), lam**2 - 4*nu)))
    r_e = -(1+lam**2-nu**2)/(2*lam)
    return (lambda u, r: ring(u, r, lam, nu),
            lambda r: minus_G(r, lam, nu), r_h, r_e, mp.mpf(0))


def myers_perry():
    def metric(z, r):
        a, b, m = 2, 1, 10
        sigma = r + a*a*(1-z) + b*b*z
        delta = (r+a*a)*(r+b*b)-m*r
        ds = mp.diag([-1, sigma/(4*z*(1-z)), sigma/(4*delta),
                      (r+a*a)*z, (r+b*b)*(1-z)])
        p = mp.matrix([1, 0, 0, a*z, b*(1-z)])
        return ds + m/sigma * p*p.T
    return (metric, lambda r: (r+4)*(r+1)-10*r, mp.mpf(4),
            mp.mpf('7.5'), mp.mpf('0.5'))


def examples():
    return [('MP', myers_perry(), ('0.45', '128')),
            ('ER', black_ring(mp.mpf(1)/2, 0), ('-0.965', '-1.015')),
            ('PS', black_ring(mp.mpf(13)/18, mp.mpf(1)/9), ('-0.965', '-1.015')),
            ('PSext', black_ring(mp.mpf(2)/3, mp.mpf(1)/9), ('-0.965', '-1.015'))]


def advanced(data, damping=10):
    seed, delta, _, _, u0 = data

    def metric(u, r):
        ref = seed(u0, r)
        h = ref[3:, 3:]
        shift = mp.inverse(h) * ref[3:, 0]
        lapse2 = mp.fdot(ref[3:, 0], shift) - ref[0, 0]
        d = delta(r)
        # dv = dt + q(r) dr/d, dangle' = dangle - q(r) shift_0(r) dr/d.
        q = mp.sqrt((d*ref[2, 2]) / (lapse2/d)) - damping*d
        j = mp.eye(5)
        j[0, 2] = -q/d
        for a in range(2):
            j[3+a, 2] = q*shift[a]/d
        return j.T * seed(u, r) * j
    return metric


def horizontal(g):
    f = -g[0, 0]
    beta = g[1:, 0]
    b = 2/(1+f**2)
    return g[1:, 1:] + (2*b-f*b**2)*beta*beta.T


def signature_data(g):
    return (mp.eigsy(g[1:, 1:], eigvals_only=True)[0],
            mp.eigsy(horizontal(g), eigvals_only=True)[0],
            -mp.inverse(g)[0, 0], mp.det(g))


def d_pair(metric, u, r, k):
    return mp.matrix([[mp.diff(lambda v: metric(v,r)[i,j], u) if k == 0 else
                       mp.diff(lambda v: metric(u,v)[i,j], r)
                       for j in range(5)] for i in range(5)])


def two_forms(metric, u, r):
    g = metric(u,r)
    f = -g[0, 0]
    dh = [d_pair(metric, u, r, k) for k in range(2)]
    df = mp.matrix([-dh[0][0, 0], -dh[1][0, 0], 0, 0])
    beta = g[1:, 0]
    db = mp.zeros(4)
    for k in range(2):
        for j in range(4):
            db[k, j] += dh[k][j+1, 0]
            db[j, k] -= dh[k][j+1, 0]
    b = 2/(1+f**2)
    bp = -4*f/(1+f**2)**2
    p = df*beta.T-beta*df.T
    raw = p-f*db
    regular = -b*db-bp*p
    deta = (1-f*b)*db-(b+f*bp)*p
    residual = f**2*regular-f*deta+(1-f*b)*p-raw
    # omega_ij = (i_T * dT-flat)_ij
    dxi = mp.zeros(5)
    dxi[1:, 0] = -df
    dxi[0, 1:] = df.T
    dxi[1:, 1:] = db
    inv = mp.inverse(g)
    raised = inv*dxi*inv
    vol = mp.sqrt(-mp.det(g))
    omega = mp.zeros(4)
    for i in range(4):
        for j in range(i+1, 4):
            k, m = [a for a in range(4) if a not in (i,j)]
            omega[i,j] = (-1)**(i+j-1)*vol*raised[k+1,m+1]
            omega[j,i] = -omega[i,j]
    return f, omega, raw, regular, residual
