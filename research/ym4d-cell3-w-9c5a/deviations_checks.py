"""Large-excursion controls for the centered hierarchy.
Tests the Maxwell projection, optimal control and a nonlinear trial on
the actual 81-shift lattice. Also tests the nested interpolation gauges.
"""
from itertools import combinations, product
import numpy as np
from stencil import (D, E, ONE, adj, check, norm, unit, expq, energy, qmul,
                     gauge, move, average, link, path_product, fresh)
from scipy.fft import fftn, ifftn


def h(n, side):
    v = np.zeros(side)
    t = np.arange(1-n, n)
    v[t] = (n-abs(t))/n**2
    return v


def face(n, side):
    u = h(n, side)
    b = sum(np.roll(u, j) for j in range(n))
    return np.einsum('i,j,k,l->ijkl', b, b, u, u)


def curl(a, i=0, j=1):
    return move(a[..., j], i)-a[..., j]-move(a[..., i], j)+a[..., i]


def dstar(p):
    a = np.zeros(p.shape+(4,))
    a[..., 0] = p-move(p, 1, -1)
    a[..., 1] = move(p, 0, -1)-p
    return a


def controls(n, side):
    mask = face(n, side)
    r = dstar(mask)
    s = 4*np.sin(np.pi*np.arange(side)/side)**2
    gram = s[:, None]+s[None, :]
    l = gram[:, :, None, None]+gram[None, None, :, :]
    l[0, 0, 0, 0] = 1.
    w = np.zeros_like(r)
    for i in range(2):
        w[..., i] = ifftn(fftn(r[..., i])/l).real
    M = (mask*curl(w)).sum()
    check(abs(M-sum((curl(w, i, j)**2).sum() for i,j in combinations(D, 2))) < 1.e-12,
          'Maxwell optimizer')
    return w, M, (mask**2).sum()


def v(n):
    return sum(a*n**(-2*k) for k, a in enumerate(
        (0., 22/45, 6/5, 37/30, 34/45, 5/18, 2/45)))


def variational():
    for side in [12, 20, 32]:
        for n in [1, 2, 4]:
            w, M, whole = controls(n, side)
            noise = sum(v(2**i) for i in range(n.bit_length()-1))/8
            print('side, stride, exact/projected versus free face norm, rate, bare fraction',
                  side, n, *np.round([M, whole, .5/(M+noise), M/(M+noise)], 8))
            check(.01 < M < .6*whole, 'unclosed-field shortcut')
            check(abs((dstar(face(n, side))**2).sum()-v(n)) < 1.e-12, 'noise power')
            check(np.max(abs(w))*n < 1. and (w*w).sum() < n*n, 'potential estimates')
    # At fixed depth the conditional optimal raw excursion is a strict
    # fraction. For many copies the common mode is cheaper.
    for copies in [1, 2, 4, 16]:
        N = .5
        M = .09768
        f = np.linspace(0., 1., 50001)
        cost = .5*(f*f/M+copies*(1.-f)**2/N)
        best = .5/(M+N/copies)
        check(abs(cost.min()-best) < 1.e-8 and abs(f[cost.argmin()]-M/(M+N/copies)) < 2.e-5,
              'common-input optimal split')


def trial():
    n, side = 4, 16
    W, M, _ = controls(n, side)
    A = M+(v(1)+v(2))/8
    iota = np.array([0., 0., 1.])
    for t in [.6, .2, .05, .01]:
        base = expq((t/A)*W[..., None]*iota)
        cost = energy(base)
        U = base
        for a in [2, 1]:
            L = len(U)//2
            eta = dstar(face(a, L))/(8*A)
            m = average(U)
            U = qmul(expq(t*eta[..., None]*iota), unit(m))
            cost += 4.*(norm(m)*norm(U-unit(m))**2).sum()
        i, j = link(U, 0), link(U, 1)
        P = path_product(i, move(j, 0), adj(move(i, 1)), adj(j))[0,0,0,0]
        print('nonlinear t, response/t, cost/t^2, optimum', t,
              P[3]/t, cost/t**2, .5/A)
        check(abs(P[3]/t-1.) < .25*t*t and abs(cost/t**2-.5/A) < .05*t*t, 'nonlinear trial')


def prolong(a):
    # Coordinate order at coarse corners. Interpolate the potential,
    # not the group-valued links. Return the generator at each subvertex.
    s = len(a)
    sh = (2*s,)*4+(3,)
    out = np.zeros(sh)
    g = {}
    for b in product((0,1), repeat=4):
        if not any(b):
            g[b] = np.zeros((s,)*4+(3,))
        else:
            mu = max(i for i in D if b[i])
            prev = tuple(b-E[mu])
            edge = np.roll(a[..., mu, :], -np.array(prev), axis=tuple(D))
            g[b] = g[prev]+edge
        ids = [c for c in g if all(x<=y for x,y in zip(c,b))]
        out[tuple(slice(q, None, 2) for q in b)] = -sum(g[c] for c in ids)/len(ids)
    return out


def interpolation():
    rng = np.random.default_rng(970)
    n = 4
    f = rng.normal(size=(n,)*4+(3,))
    a = np.stack([move(f, i)-f for i in D], axis=-2)
    w = prolong(a)
    fine = np.zeros((2*n,)*4+(4,3))
    for mu in D:
        r = a[..., mu, :]
        for j in D:
            if j != mu:
                r = np.repeat(r, 2, axis=j)
        sl = [slice(None)]*4
        sl[mu] = slice(1, None, 2)
        fine[tuple(sl)+(mu,)] = r
    b = fine+np.stack([w-move(w, j) for j in D], axis=-2)
    check(np.linalg.norm(fine)/np.linalg.norm(a) > 2.82, 'unsplit tree loss')
    for p in [2, 4]:
        ratio = (np.sum(abs(b)**p)/np.sum(abs(a)**p))**(1/p)
        check(ratio <= .5*16**(1/p)+1.e-12, 'coarse interpolation inequality')
    check(np.max(abs(b)) <= .5*np.max(abs(a))+1.e-12, 'sup interpolation')
    # Constant coarse directions attain all three bounds. A flat torus
    # field represented by constants need not be an exact gradient.
    a = np.broadcast_to(np.eye(4,3), a.shape)
    w = prolong(a)
    for mu in D:
        delta = w-move(w, mu)
        sl = [slice(None)]*4
        sl[mu] = slice(1, None, 2)
        delta[tuple(sl)] += np.eye(4,3)[mu]
        check(np.max(abs(delta-.5*np.eye(4,3)[mu])) < 1.e-15, 'constant test')
    print('interpolation and uncorrected tree foil passed')


def nonlinear_interpolation():
    # Random small coarse links and an arbitrary gauge on the fine tree.
    # A true gradient at first order must interpolate with only O(t^2)
    # correction, including when crossing the block interface.
    rng = np.random.default_rng(678)
    n = 4
    f = rng.normal(size=(n,)*4+(3,))
    a = np.stack([move(f, i)-f for i in D], axis=-2)
    p = prolong(a)
    A = np.zeros((2*n,)*4+(4, 3))
    for mu in D:
        b = a[..., mu, :]
        for i in D:
            if i != mu:
                b = np.repeat(b, 2, axis=i)
        sl = [slice(None)]*4
        sl[mu] = slice(1, None, 2)
        A[tuple(sl)+(mu,)] = b
    b = A+np.stack([p-move(p, j) for j in D], axis=-2)
    for t in [.01, .003, .001]:
        Z = expq(t*A)
        g = unit(rng.normal(size=Z.shape[:-2]+(4,)))
        g[::2, ::2, ::2, ::2] = ONE
        X = gauge(Z, g)
        x = gauge(X, qmul(expq(t*p), adj(g)))
        err = np.max(abs(x[..., 1:]-t*b))
        check(err < 20*t*t, 'nonlinear block interpolation')
    print('nonlinear gauge interpolation passed')


def chart_volume():
    # Covering the full local gauge group by a pointwise net alone
    # has no speed-uniform estimate when log(1/t) is unbounded.
    # On a spanning tree balls and the matching exponential bound
    # cancel the full (t/m)^(3*(V-1)) factor.
    from math import lgamma, log
    for m in [2, 4, 8, 16, 32, 128]:
        N = m**4-1
        for t in [.01, 1.e-30, 1.e-100]:
            lower = 3*N*log(t/m)-2*N
            upper = 3*N*log(t*m)+1.5*N*log(np.pi)-lgamma(1.5*N+1)
            check(abs(upper-lower) < 12*N, 'matching powers of chart volume')
    print('gauge entropy powers cancel uniformly')


if __name__ == '__main__':
    interpolation()
    nonlinear_interpolation()
    chart_volume()
    variational()
    trial()
