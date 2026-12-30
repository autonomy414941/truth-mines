"""Checks of the finite-patch relative entropy comparison and its failure modes."""
import numpy as np
from scipy.special import ive
from scipy.integrate import quad
from math import log, pi, exp
from stencil import (average, gauge, expq, unit, norm, ONE, check, E,
                     qmul)
from star_checks import put_star


def shifted_logz(t):
    # log z(t)-t
    return 0. if t == 0 else log(2*ive(1, t)/t)


def mean(t):
    return 0. if t == 0 else ive(2, t)/ive(1, t)


def relative(k, a, b):
    la, lb = np.linalg.norm(a), np.linalg.norm(b)
    m, n = k*la, k*lb
    ea = a*mean(m)/la if m else 0.*a
    return k*(np.dot(a-b, ea)+lb-la) + shifted_logz(n)-shifted_logz(m)


def analytic_check():
    rng = np.random.default_rng(295)
    worst = 0.
    for k in (.05, 1., 4., 16., 64., 256., 1024., 10000.):
        for t in (0., k/16, k/8, k/3, k):
            check(0 <= t*(1-mean(t)) < 2., 'tilted first moment')
            if t < 1000:
                direct = 2/pi*quad(lambda x: exp(t*(np.cos(x)-1))*np.sin(x)**2,
                                   0., pi, epsabs=1.e-15)[0]
                check(abs(log(direct)-shifted_logz(t)) < 1.e-9, 'Bessel integral')
        for _ in range(80):
            a = ONE*rng.uniform(.5, 1.)
            b = a+rng.normal(size=4)*rng.random()**2
            b /= max(1., np.linalg.norm(b))
            r = relative(k, a, b)
            check(r >= -1.e-10, 'nonnegative entropy')
            worst = max(worst, r/(1+k*np.dot(a-b, a-b)))
    # With means at the origin, the O(k ||a-b||^2) comparison fails.
    k = 10000.
    a, b = ONE*0., ONE*.01
    large = relative(k, a, b)/(1+k*np.dot(a-b, a-b))
    check(large > 40, 'small-mean obstruction')
    print('KL / (1+k |a-b|^2), good-input max and zero-mean control', worst, large)


def patches():
    rng = np.random.default_rng(641)
    l = 12
    # Changing just the 8 spokes cannot change any nonincident mean.
    u = unit(rng.normal(size=(l,)*4+(4, 4)))
    w = u.copy()
    for i in range(4):
        for x in (np.zeros(4, dtype=int), -E[i]):
            w[tuple(x)+(i,)] = unit(rng.normal(size=4))
    diff = norm(average(u)-average(w))[..., 0]
    print('number of affected means in a rough exterior', np.count_nonzero(diff > 1.e-14))
    check(np.count_nonzero(diff > 1.e-14) == 8, 'star locality')
    # A large arbitrary gauge change must preserve the reset prescription.
    g = unit(rng.normal(size=(l,)*4+(4,)))
    pattern = np.vstack((np.tile(ONE, (4, 1)), np.tile(-ONE, (4, 1))))
    target = put_star(l, pattern)
    gauged = gauge(target, g)
    got = average(gauged)
    expected = gauge(put_star(l//2, pattern/8), g[::2, ::2, ::2, ::2])
    check(np.max(abs(got-expected)) < 3.e-14, 'frame shift')
    # Check the errors with a nonzero random cap perturbation.
    y = rng.normal(size=(l,)*4+(4, 3))
    r = 1.e-4
    w = qmul(gauged, expq(r*y/norm(y)))
    perturb = np.max(norm(average(w)-expected))
    check(perturb < 10*r, 'finite-patch Lipschitz bound')
    print('max mean error in random frames with cap 1e-4', perturb)


if __name__ == '__main__':
    analytic_check()
    patches()
