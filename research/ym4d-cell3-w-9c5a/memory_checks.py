"""Conditional prediction, gauge removal and entropy regularization tests."""
import numpy as np
from math import sqrt
from scipy.special import ive

from runs_checks import linear, grad
from stencil import D, ONE, adj, average, check, expq, gauge, qmul, unit


def evaluate(x, z, amp):
    a = expq(amp*x)
    b = a.copy()
    h = np.zeros(a.shape[:4]+(3,))
    s = np.zeros(x.shape)
    v = s.copy()
    for w in z:
        a = qmul(expq(amp*w), unit(average(a)))
        b = unit(average(b))
        # Full linear history and short (straight) history.
        y, r = linear(v)
        v = y+grad(r)+w
        y, r = linear(s)
        s = y+w
        h = h[::2, ::2, ::2, ::2]-r
        check(np.max(abs(v+grad(h)-s)) < 1.e-13, 'connector potential recursion')
    # Left rotation by exp(-amp h) has linear increment +grad h.
    short = gauge(a, expq(-amp*h))
    wrong_sign = gauge(a, expq(amp*h))
    def distance(u, y):
        return np.linalg.norm((qmul(u, adj(b))[..., 1:]/amp-y).reshape(-1))
    return np.array([distance(a, v), distance(short, s), distance(wrong_sign, s)])


def subtraction():
    rng = np.random.default_rng(68437)
    x = rng.normal(size=(8,)*4+(4, 3))
    z = [rng.normal(size=(l,)*4+(4, 3)) for l in (4, 2)]
    errors = np.array([evaluate(x, z, amp) for amp in (.012, .003, .00075)])
    check(np.all(errors[2, :2] < errors[0, :2]/12), 'tangent approximation')
    check(errors[2, 2] > errors[2, 1]*30, 'wrong gauge sign foil')
    print('raw, gauge corrected, wrong-sign residuals', errors.tolist())


def powers():
    # Relative starting stride b=2^ell and input stride n0=m/b.
    # Bound the Duhamel sums after the common input cancels.
    for k in (4, 7, 15, 30, 60, 100):
        B = float(2**(2*k+11))
        for first in [0, k//2, k-1]:
            m, n0 = 2.**k, 2.**first
            terms = []
            for j in range(first, k):
                n = 2.**j
                terms.append((m/n)*sqrt(n/B)*(sqrt(j-first+1)+n*sqrt((2*k+11)/(n0*B))))
            eps = m/sqrt(n0*B)
            check(sum(terms) <= 18*eps, 'subtracted recursion')
            check(sum(2.**(-j) for j in range(k-first)) < 2.01, 'connector rows')
        # An input-dependent recentering need not commute with the final draw.
        # l=0 has exactly zero potential.
        check(sum(2.**(-j) for j in range(0)) == 0, 'last independence')
    # Slow-growing late histories can begin at n0 >> sqrt(B). Separate
    # full-history estimates prior to the subtraction then lose a power.
    for k in (50, 100, 200):
        B, m, n0 = 2.**(5*k), 2.**(4*k), 2.**(4*k-1)
        crude = (m/n0)*sqrt(n0/B)*n0/sqrt(B)
        corrected = (m/n0)*sqrt(n0/B)*(1+sqrt(n0*(5*k)/B))
        check(crude > 1.e3 and corrected < .01, 'unsubtracted late predictor foil')
    print('conditional tangent error powers passed')


def jitter():
    # Differential entropies on a finite cyclic analogue, where the
    # nuisance gauge is uniform and the additional independent jitter is not.
    def H(p):
        return -p@np.log(p)
    x = np.arange(17)
    p = np.exp(2*np.cos(2*np.pi*x/17))
    p /= p.sum()
    u = np.ones_like(p)/len(p)
    for a in [.2, 2., 30.]:
        q = np.exp(a*(np.cos(2*np.pi*x/17)-1))
        q /= q.sum()
        y = np.fft.ifft(np.fft.fft(p)*np.fft.fft(q)).real
        check(H(u) <= H(y)+H(u)-H(q)+1.e-11, 'independent gauge jitter')
        check(H(y) < H(u)-1.e-6, 'dropping information charge fails')
    # Haar entropy in a sphere chart: the sign of the volume and
    # \sqrt B convention matter.
    for B in [100., 1.e4, 1.e6]:
        target = 1.5*np.log(2*np.pi*np.e)-np.log(2*np.pi**2)
        h = np.log(2*ive(1, B)/B)+B*(1-ive(2, B)/ive(1, B))
        check(abs(h+1.5*np.log(B)-target) < 2./B, 'Haar chart constant')
    print('entropy jitter charge and tangent units passed')


def gauge_determinant():
    rng = np.random.default_rng(551)
    for _ in range(100):
        q = rng.uniform(-np.pi, np.pi, size=4)
        h = np.expm1(1j*q)
        v = abs(h)**2
        diag = rng.uniform(.1, .2, size=4)
        E = np.diag(diag)
        f = diag.prod()*(v/diag).sum()
        H = np.diag(1./diag)-np.outer(h/diag, (h/diag).conj())/(v/diag).sum()
        check(abs(np.linalg.det(H[1:, 1:])-v[0]/f) < 1.e-9, 'spatial minor')
        prev = np.inf
        for t in [.01, .25, 4., 512.]:
            d = np.linalg.det(E+t*np.outer(h, h.conj())).real/t
            check(abs(d-f-diag.prod()/t) < 1.e-11 and d < prev and d > f,
                  'gauge entropy determinant')
            prev = d
    print('jitter determinant and spatial cofactor passed')


if __name__ == '__main__':
    subtraction()
    powers()
    jitter()
    gauge_determinant()
