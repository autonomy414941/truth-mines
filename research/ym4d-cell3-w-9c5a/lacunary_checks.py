"""Lacunary SU(2) paths. The exact symbol, reduced nonlinear recursion,
full 81-shift comparison, mixed modes, and finite-amplitude drift."""
import itertools as it
from fractions import Fraction as F
from collections import defaultdict

import numpy as np
from stencil import adj, check, norm, unit, expq, qmul, ONE, average, path_product


def paths(mu):
    for z in it.product((-1, 0, 1), repeat=2):
        a = tuple(it.permutations((i, s) for i, s in enumerate(z) if s))
        weight = F(1, 4*len(a)**2*2**len(a[0]))
        for lead, trail in it.product(a, repeat=2):
            yield weight, (lead+((mu, 1), (mu, 1))
                           + tuple((i, -s) for i, s in trail[::-1]))


def symbol(mu):
    coeff = defaultdict(F)
    for prob, path in paths(mu):
        directed = []
        t = 0
        for i, s in path:
            directed.append(((-1)**i*s, min(t, t+s)))
            t += s
        check(t == 2, 'wrong endpoint')
        for (a, x), (b, y) in it.combinations(directed, 2):
            coeff[abs(x-y)] += a*b*((y > x)-(y < x))*prob
    return {k: v for k, v in coeff.items() if v}


def phase(d):
    x = np.pi/d
    y = x*2.**np.arange(round(np.log2(d)))
    sn = np.sin(y)
    b = (7*np.sin(2*y)-6*np.sin(4*y)-np.sin(6*y))/8
    return -d/4*np.sin(2*x)+sum(.5*np.pi/y*sn**2*(sn/y/np.sinc(1/d))**8*b)


def curve(m, periods):
    t = 2*np.pi*np.arange(m)
    z = sum(np.sqrt(d/m)*np.exp(1j*(t/d % (2*np.pi))) for d in periods)
    return np.stack([z.real, z.imag, np.zeros(m)], axis=-1)


def start(u, eps):
    g = expq(.5*eps*u)
    gn = np.roll(g, -1, axis=0)
    return np.stack([qmul(adj(g), gn), qmul(g, adj(gn))], axis=1)


def step(a):
    m = len(a)
    ans = np.zeros((m//2, 2, 4))
    for mu in range(2):
        for p, path in paths(mu):
            t = np.arange(0, m, 2)
            b = ONE
            for i, s in path:
                if s < 0:
                    t -= 1
                v = a[t % m, i]
                b = qmul(b, v if s > 0 else adj(v))
                if s > 0:
                    t += 1
            ans[:, mu] += float(p)*b
    return ans


def chain(u, eps):
    a = start(u, eps)
    small = 1.
    while len(a) > 1:
        b = step(a)
        small = min(small, norm(b).min())
        a = unit(b)
        check(np.max(abs(a[:, 1]-a[:, 0]*[1, -1, -1, 1])) < 3.e-12, 'exchange')
    return a[0, 0], small


def full_test():
    m = 8
    u = curve(m, [4, 8])
    eps = 1.15
    idx = np.arange(m)
    t = (idx[:, None]+idx[None, :]) % m
    a = start(u, eps)
    b = np.broadcast_to(ONE, (m,)*4+(4, 4)).copy()
    b[..., :2, :] = a[t][:, :, None, None]
    while len(a) > 1:
        a = unit(step(a))
        b = unit(average(b))
        t = t[::2, ::2]//2
        check(np.max(abs(a[t][:, :, None, None]-b[..., :2, :])) < 3.e-14, '4D projection')
        check(np.max(abs(b[..., 2:, :]-ONE)) < 3.e-14, 'spectator directions')
    print('4D and reduced stencils agree, final link', np.round(a[0, 0], 8))


def strip_test():
    m = 8
    u = curve(m, [8])
    eps = .5
    g = expq(eps*u)
    v = qmul(adj(g), np.roll(g, -1, axis=0))
    t = (np.arange(m)[:, None]+np.arange(m)[None, :]) % m
    b = np.broadcast_to(ONE, (m, m, 8*m, m, 4, 4)).copy()
    sl = b[:, :, :, :, 0, :]
    sl[:, :, :m+1, :, :] = v[t][:, :, None, None, :]
    sl[:, :, -m:, :, :] = v[t][:, :, None, None, :]
    while b.shape[0] > 1:
        b = unit(average(b))
    b = b[0, 0, :, 0, :, :]
    h = chain(u, eps)[0]
    check(abs(h[0]-b[0, 0, 0]) < 3.e-14, 'strip interior')
    check(norm(b[3, 0]-ONE).item() < 3.e-14, 'strip exterior')
    join = ONE
    q = []
    for i in range(3):
        join = qmul(join, b[i, 2])
        p = path_product(b[i, 0], b[i, 2], adj(b[i+1, 0]), adj(b[i, 2]))
        q.append(norm(p-ONE).item())
    big = path_product(b[0, 0], join, adj(b[3, 0]), adj(join))
    check(abs(big[0]-h[0]) < 3.e-14, 'terminal rectangle')
    check(max(q) >= 2*np.sin(np.arccos(h[0])/6)-1.e-12, 'strip geodesic bound')
    print('strip rectangle and constituent chords', round(norm(big-ONE).item(), 6),
          np.round(q, 6))


if __name__ == '__main__':
    check(symbol(0) == symbol(1) == {1: F(7, 8), 2: F(-3, 4), 3: F(-1, 8)}, 'symbol')
    print('path symbol', symbol(0))
    full_test()
    strip_test()
    for ds in [[4], [8], [16], [8, 16, 32], [8, 64, 128], [2**j for j in range(3, 11)]]:
        u = curve(max(ds), ds)
        eps = 1.e-3
        h1 = chain(u, eps)[0]
        h2 = chain(u, 2*eps)[0]
        quad = (16*h1[3]-h2[3])/(12*eps**2)
        exact = sum(map(phase, ds))
        print('periods', ds, 'analytic', round(exact, 10), 'measured', round(quad, 10))
        check(abs(quad-exact) < 1.e-8, 'quadratic drift')
        check(norm(h1[1:3]).item() < 1.e-6, 'in-plane return')
    lim = phase(2**44)
    check(-1.373 < lim < -1.371, 'limiting drift')
    print('single-mode limit', lim)
    for k in range(3, 44):
        check(phase(2**k) < -1/3 and abs(phase(2**k)-lim) < 40./4**k+2.e-14, 'mode estimates')
    for k in [4, 6, 8, 10, 12, 14, 16]:
        m = 1 << k
        ds = [1 << i for i in range(3, k+1)]
        u = curve(m, ds)
        eps = 1/np.sqrt(k)
        h, r = chain(u, eps)
        pred = sum(map(phase, ds))/k
        angle = np.arctan2(h[3], h[0])
        print(k, 'epsilon', round(eps, 6), 'angle', round(angle, 6),
              'quadratic', round(pred, 6), 'in plane', round(norm(h[1:3]).item(), 6),
              'min mean', round(r, 6))
        if k >= 10:
            check(r > 1-2./k and angle < -.6, 'persistent order-one terminal drift')
