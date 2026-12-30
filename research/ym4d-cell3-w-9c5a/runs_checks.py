"""Tests of run splitting, accumulated innovations and the compact recursion."""
from math import log, sqrt
import numpy as np

from stencil import D, E, OFFSETS, ONE, adj, average, check, expq, move, qmul, unit


def split_test():
    rng = np.random.default_rng(33517)
    for k in (1, 4, 7, 11):
        n = 2**k
        u = expq(.03*rng.normal(size=(n, 3)))
        initial = u[:, 1:].sum(axis=0)
        z = 0.
        for i in range(k):
            x, y = u[::2], u[1::2]
            a = np.linalg.norm(x-ONE, axis=-1)
            b = np.linalg.norm(y-ONE, axis=-1)
            v = qmul(x, y)
            delta = v[:, 1:]-x[:, 1:]-y[:, 1:]
            check(np.all(np.linalg.norm(delta, axis=-1) <= a*b+1.e-15), 'paired chord gain')
            z += a@b
            u = v
        check(np.linalg.norm(initial-u[0, 1:]) <= z+1.e-13, 'binary linearization')
        print('length, actual residual, binary bound, crude count', n,
              float(np.linalg.norm(initial-u[0, 1:])), float(z), .03**2*n**2)
    # The straight product estimate is essential. Two coherent axes build a
    # commutator quadratic in the length even for arbitrarily small angles.
    for n in (16, 256, 4096):
        x = expq(np.array([.01/n, 0., 0.]))
        y = expq(np.array([0., .01/n, 0.]))
        for k in range(n.bit_length()-1):
            x, y = qmul(x, x), qmul(y, y)
        check(qmul(x, y)[3] > .999e-4, 'coherent commutator foil')


def read(a, z, mu):
    return np.roll(a[..., mu, :], -np.asarray(z), axis=tuple(D))[::2, ::2, ::2, ::2]


def linear(w):
    sh = tuple(l//2 for l in w.shape[:4])
    straight = np.zeros(sh+(4, 3))
    H = np.zeros(sh+(3,))
    heads = {}
    for z in OFFSETS:
        d = sum(map(abs, z))
        c = 2.**(-4-d)
        X = np.zeros_like(H)
        for i in D:
            if z[i]:
                y = tuple(z-z[i]*E[i])
                X += (heads[y]+z[i]*read(w, z if z[i] < 0 else y, i))/d
        heads[z] = X
        H += c*X
        for i in D:
            straight[..., i, :] += c*(read(w, z, i)+read(w, z+E[i], i))
    return straight, -H


def grad(h):
    return np.stack([move(h, i)-h for i in D], axis=-2)


def recursion():
    rng = np.random.default_rng(2534)
    w = rng.normal(size=(8,)*4+(4, 3))
    h = rng.normal(size=(8,)*4+(3,))
    s, b = linear(grad(h))
    check(np.max(abs(s+grad(b)-grad(h[::2, ::2, ::2, ::2]))) < 2.e-14,
          'exact restriction of gradients')
    s, b = linear(w)
    a, c = linear(s)
    v, z = linear(s+grad(b))
    exact = v+grad(z)
    expanded = a+grad(c+b[::2, ::2, ::2, ::2])
    check(np.max(abs(exact-expanded)) < 2.e-14, 'endpoint decomposition')
    err = []
    for size in (.04, .01, .0025):
        u = expq(size*w)
        M = unit(average(unit(average(u))))
        err.append(np.max(abs(M[..., 1:]/size-exact)))
    check(err[-1] < err[0]/12, 'actual centered nonlinear tangent')
    print('two-step errors after division by input amplitude', list(map(float, err)))


def bounds():
    # Row norm for one direction of S^k from squared tent and box weights.
    for k in range(35):
        n = 2**k
        x = (2*n*n+1)/(3*n**3)
        y = (11*n**4+5*n*n+4)/(20*n**3)
        check(sqrt(y*x**3) <= 1.01/n, 'white-noise attenuation')
        if k < 9:
            a = (n-np.abs(np.arange(1-n, n)))/n**2
            b = np.convolve(a, np.ones(n))
            check(abs(a@a-x) < 2.e-14 and abs(b@b-y) < 2.e-13, 'exact integer masks')
    for k in [12, 20, 50, 100, 200]:
        B = 2.**k
        N = max(1, int(B/(log(B)**4)))
        m = 1 << (N.bit_length()-1)
        levels = [2**j for j in range(m.bit_length())]
        nonlinear = sum(m/n*(n*log(B)/B) for n in levels)
        check(nonlinear <= 3*sqrt(m/B)*sqrt(m*log(B)**4/B), 'high event bootstrap')
        check(max(sqrt(n/B)*log(n+1) for n in levels) <= 1, 'line splitting applicability')
        for n in levels:
            check(sum((n/l)*l for l in levels if l <= n) <= 2*n*(1+log(n)),
                  'accumulated quadratic error')
    print('innovation norms and bootstrap powers passed')


if __name__ == '__main__':
    split_test()
    recursion()
    bounds()
