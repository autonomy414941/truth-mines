"""Tests of the centered Gaussian reference and the one-charge counting estimate."""
import itertools
from math import pi

import numpy as np

from stencil import check, D

PLANES = list(itertools.combinations(D, 2))


def symbol(q, m, gamma=8.):
    # Direct four-dimensional aliases of an output link transverse representative.
    hq = 2*np.sin(q/2)
    e = np.zeros(4)
    n = 1
    while n <= m:
        p = (q[:, None]+2*pi*np.arange(n))/n
        hp = 2*np.sin(p/2)
        w = np.divide(hq[:, None], n*hp, out=np.ones_like(hp), where=hp != 0)**2
        if n == m:
            d = sum(hp[i].reshape(tuple(n if j == i else 1 for j in D))**2 for i in D)
            prod = np.einsum('i,j,k,l->ijkl', *(w**2))
            for mu in D:
                e[mu] += np.sum(prod*w[mu].reshape(tuple(n if j == mu else 1 for j in D))/d)/n**2
        else:
            for mu in D:
                e[mu] += np.prod([sum(w[j]**(2+(j == mu))) for j in D])/(gamma*n**2)
        n *= 2
    rho = np.array([1/(e[i]*e[j]*sum(hq**2/e)) for i, j in PLANES])
    return e, rho


def mask(f):
    # Separable form of the centered triangular shift and 2x2 flux sum.
    t = f
    for i in D:
        t = (np.roll(t, 1, axis=i)+2*t+np.roll(t, -1, axis=i))/4
    out = []
    for j, (a, b) in enumerate(PLANES):
        g = t[..., j]
        g = g+np.roll(g, -1, axis=a)
        out.append((g+np.roll(g, -1, axis=b))[::2, ::2, ::2, ::2])
    return np.stack(out, axis=-1)


def curl(n):
    return np.stack([n[..., a]-np.roll(n[..., a], -1, axis=b)
                     + np.roll(n[..., b], -1, axis=a)-n[..., b] for a, b in PLANES], axis=-1)


def normsq(v):
    return np.sum(v*v)


def potential(f, t):
    a = np.abs(f)
    return np.sum(a*a + np.where(a <= t, a*a, 2*t*a-t*t))


def counts():
    rng = np.random.default_rng(905)
    for model in ('constant', 'wave', 'spikes', 'random'):
        l = 16
        f = np.zeros((l,)*4+(6,))
        if model == 'constant':
            f[..., 0] = .035
        elif model == 'wave':
            n = np.zeros((l,)*4+(4,))
            n[..., 2] = np.sin(np.arange(l)[None, :, None, None]*(2*pi/l))
            f = curl(n)
        elif model == 'spikes':
            f[1, 2, 3, 5, :] = 100.
        else:
            f = rng.normal(size=f.shape)
        raw, base = normsq(f), normsq(f)
        total, spent = int(np.sum(abs(f) >= .5)), 0.
        for j in range(3):
            m = mask(f)
            check(normsq(m) <= normsq(f)*(1+1.e-12), 'L2 contraction')
            noise = .005*rng.normal(size=m.shape[:4]+(4,))
            new = m + curl(noise)
            spent += normsq(noise)
            raw += normsq(new)
            total += int(np.sum(abs(new) >= .5))
            for t in (.015625, .0625, .25):
                check(potential(new, t)+9*t*t*np.sum(abs(new) >= 8*t)
                      <= potential(f, t)+425*normsq(noise)+1.e-9, 'capped dissipation')
            f = new
        check(.25*total <= 16*base+3024*spent, 'space-scale count')
        print(model, 'stack L2 ratio', round(float(raw/base), 5), 'flags', total)
    for k in (1, 4, 16, 64, 256):
        # Closed low-momentum curl, not a zero-mode example. At frequency
        # theta_i, the norm ratio includes one plane sum and a triangular filter.
        theta = (2*pi/32)*2.**(-k)
        n = accumulating = 1.
        for _ in range(k):
            n *= np.cos(theta/2)**6
            accumulating += n
            theta *= 2
        print('depth, coherent energy ratio', k, float(accumulating))
        check(accumulating > .98*(k+1), 'failure of an l2 scale sum')


def aliases():
    for q in [np.array([1.1, .25, -.3, .91]), np.array([pi]*4),
              np.array([.0003, 0., 0., 0.]), np.array([pi, 0., 0., 0.])]:
        prev = None
        diffs = []
        for m in [1, 2, 4, 8, 16, 32]:
            e, rho = symbol(q, m)
            check(np.min(rho) > .1 and np.max(rho) < 10, 'sampled ellipticity')
            if prev is not None:
                diffs.append(float(m*m*np.max(abs(prev-rho))))
            prev = rho
            if q[1] == q[2] == q[3] == 0:
                _, tuned = symbol(q, m, 16/3)
                check(abs(tuned[0]-1.) < 2.e-14, 'axis tuning')
        print('q', q, 'm^2 times successive differences', np.round(diffs, 7))
        check(max(diffs) < 40., 'quadratic alias rate')


def loop_test():
    # Independent check on a short spatial ring over three scales. The series
    # is the log determinant of I+G D, not the determinant itself.
    rng = np.random.default_rng(91)
    levels = (16, 8, 4)
    size = sum(levels)
    hess = np.zeros((size, size))
    perturb = np.zeros_like(hess)
    a = 0
    for j, l in enumerate(levels):
        ids = a+np.arange(l)
        hess[ids, ids] = 3.
        nbr = np.roll(ids, 1)
        hess[ids, nbr] = hess[nbr, ids] = -1.
        perturb[ids, ids] = rng.uniform(-.1, .1, l)
        if j+1 < len(levels):
            parents = a+l+np.arange(l)//2
            perturb[ids, parents] = perturb[parents, ids] = .025
        a += l
    a = np.linalg.solve(hess, perturb)
    r = np.max(np.sum(abs(a), axis=1))
    check(r < .25, 'log radius')
    b, series = np.eye(size), 0.
    for n in range(1, 17):
        b = b@a
        series += (-1)**(n+1)*np.trace(b)/n
    exact = np.linalg.slogdet(np.eye(size)+a)[1]
    check(abs(series-exact) < 1.e-13, 'log determinant identity')
    # Positive definite does not imply that a power series in the perturbation converges.
    check(np.linalg.eigvalsh(2.1*hess).min() > 0 and 1.1**64/64 > 1.,
          'large perturbation foil')
    print('log series ratio and residual', float(r), float(abs(series-exact)))


if __name__ == '__main__':
    aliases()
    counts()
    loop_test()
