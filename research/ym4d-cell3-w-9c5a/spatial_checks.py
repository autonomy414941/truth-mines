"""Tests for the centered spatial observable and conditional score argument."""
from itertools import product
from math import sqrt
import numpy as np

from stencil import ONE, adj, check, expq, norm, qmul, unit

D = range(3)
E = np.eye(3, dtype=int)
O = sorted(product((-1, 0, 1), repeat=3), key=lambda z: sum(map(abs, z)))


def links(shape):
    return np.broadcast_to(ONE, shape+(3, 4)).copy()


def move(a, i):
    return np.roll(a, -1, axis=i)


def get(a, z, i):
    return np.roll(a[..., i, :], -np.array(z), axis=tuple(D))[::2, ::2, ::2]


def rotate(q, v):
    return qmul(qmul(q, np.concatenate((np.zeros_like(v[..., :1]), v), -1)), adj(q))[..., 1:]


def gauge(x, g):
    return np.stack([qmul(qmul(g, x[..., i, :]), adj(move(g, i))) for i in D], axis=-2)


def vertical(x, u):
    return np.stack([u-rotate(x[..., i, :], move(u, i)) for i in D], axis=-2)


def center(x):
    out = links(tuple(m//2 for m in x.shape[:3]))*0.
    prefix = {}
    for z in O:
        d = sum(map(abs, z))
        P = ONE if d == 0 else np.zeros_like(out[..., 0, :])
        for i in D:
            if z[i]:
                y = tuple(z-z[i]*E[i])
                c = get(x, y, i) if z[i] > 0 else adj(get(x, z, i))
                P += qmul(prefix[y], c)/d
        prefix[z] = P
        for i in D:
            Q = qmul(get(x, z, i), get(x, z+E[i], i))
            tail = ONE if d == 0 else adj(move(P, i))
            out[..., i, :] += 2.**(-3-d)*qmul(qmul(P, Q), tail)
    return unit(out)


def variation(x, w):
    eps = 2.e-6
    a, b = (center(qmul(expq(u*eps*w), x)) for u in (1., -1.))
    return qmul((a-b)/(2*eps), adj(center(x)))[..., 1:]


def flat_terms(w):
    shape = tuple(n//2 for n in w.shape[:3])
    h = np.zeros(shape+(3,))
    s = np.zeros(shape+(3, 3))
    prefix = {}
    for z in O:
        d = sum(map(abs, z))
        P = np.zeros_like(h)
        for i in D:
            if z[i]:
                y = tuple(z-z[i]*E[i])
                P += (prefix[y]+z[i]*get(w, y if z[i] > 0 else z, i))/d
        prefix[z] = P
        h += 2.**(-3-d)*P
        for i in D:
            s[..., i, :] += 2.**(-3-d)*(get(w, z, i)+get(w, z+E[i], i))
    return s, h


def square(x):
    a, b = x[..., 0, :], x[..., 1, :]
    return qmul(qmul(a, move(b, 0)), adj(qmul(b, move(a, 1))))


def spatial():
    rng = np.random.default_rng(641)
    sh = (6,)*3
    u = rng.normal(size=sh+(3, 3))
    v = rng.normal(size=sh+(3,))
    w = rng.normal(size=sh+(3, 3))
    g = unit(rng.normal(size=sh+(4,)))
    S, H = flat_terms(w)
    check(np.linalg.norm(S) <= np.linalg.norm(w)/sqrt(2), 'spatial contraction')
    f = variation(links(sh), w)
    check(np.max(abs(f-S-vertical(links((3,)*3), H))) < 2.e-8, 'flat derivative')
    for a in [.21, .013]:
        x = expq(a*u)
        p = center(x)
        check(np.max(abs(center(gauge(x, g))-gauge(p, g[::2, ::2, ::2]))) < 1.e-13,
              'spatial equivariance')
        err = np.max(abs(variation(x, vertical(x, v))-vertical(p, v[::2, ::2, ::2])))
        check(err < 1.e-8, 'exact vertical transport')
        print('amplitude, vertical derivative residual', a, float(err))
    # Constant equal-color deformation attains the straight norm. A
    # localized site gauge shows the full derivative can be much larger.
    a = np.ones_like(w)
    s, _ = flat_terms(a)
    check(abs(np.linalg.norm(s)/np.linalg.norm(a)-1/sqrt(2)) < 1.e-12,
          'straight norm is sharp')
    v *= 0.
    v[0, 0, 0, 0] = 1.
    w = vertical(links(sh), v)
    r = np.linalg.norm(variation(links(sh), w))/np.linalg.norm(w)
    check(abs(r-1.) < 1.e-7, 'unprojected derivative foil')
    print('straight and localized vertical norm ratios', 1/sqrt(2), float(r))


def slope():
    # Center the observed square away from the periodic wraparound, so
    # a constant slope has exactly the claimed derivative.
    x = np.zeros((16,)*3+(3, 3))
    x[..., 1, 2] = np.arange(16)[:, None, None]/16
    eps = .0001
    p = square(center(center(expq(eps*x))))
    z = p[2, 2, 2, 1:]/eps
    check(np.max(abs(z-[0., 0., 1.])) < 2.e-8, 'slope normalization')
    # A longitudinal slope in the link direction itself gives zero curl.
    x[..., 1, 2] = np.arange(16)[None, :, None]/16
    p = square(center(center(expq(eps*x))))
    check(np.max(abs(p[2, 2, 2]-ONE)) < 1.e-12, 'longitudinal template')
    print('coarse curl response to the transverse slope', z)


def radial():
    # div( (sin(2r)/2) y/r ) in three dimensions is 3 at the origin.
    def v(x):
        r = np.linalg.norm(x)
        return np.sinc(2*r/np.pi)*x
    rng = np.random.default_rng(75)
    a = np.r_[0., np.arange(1, 19)*np.pi, rng.uniform(0, 100, 300)]
    eps = 1.e-5
    for r in a:
        u = rng.normal(size=3)
        x = r*u/np.linalg.norm(u)
        div = np.trace(np.stack([(v(x+eps*t)-v(x-eps*t))/(2*eps) for t in E]))
        exact = np.cos(2*r)+2*np.sinc(2*r/np.pi)
        check(abs(div-exact) < 2.e-8, 'radial divergence')
        check(exact >= 1-2*np.sin(r)**2-2*abs(np.sin(r))-1.e-12, 'divergence floor')
    check(np.max(abs(np.sin(np.arange(16)*np.pi))) < 1.e-13, 'resonance foil')
    # A local smooth map can have arbitrarily small conditional variance
    # on exceptional fibers, despite a uniform mean-square score bound.
    for k in (16, 256, 4096):
        p = 1/k
        sigma = 1/sqrt(k)
        check(p/sigma**2+(1-p) < 2 and sigma**2 < .1, 'average vs all conditioning')
    print('radial identity, resonances and rare fibers passed')


def cutoff_cost():
    for k in (3, 5, 15, 63, 180):
        m = 2.**k
        c = sum((2.**j/m)**.5 for j in range(k+1))
        grad = sum((m/2.**j)**.5/2.**(.5*j) for j in range(k+1))
        check(c < 3.42 and grad < 2.01*sqrt(m), 'summable cutoff derivative')
        for a in (.2, .5, .8):
            B = m**(1/a)
            tau = sqrt(1+m*m/B)
            check(grad**2 <= 5*tau**2*B/m, 'Dirichlet comparison')
            check(abs(tau**2/m/(1/m+m/B)-1.) < 1.e-12, 'smoothing loss')
    print('summable cutoffs and smoothing scales passed')


if __name__ == '__main__':
    spatial()
    slope()
    radial()
    cutoff_cost()
