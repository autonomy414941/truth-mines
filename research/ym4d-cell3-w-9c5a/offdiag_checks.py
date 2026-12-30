"""Raw lattice curls, separated Wick cycles and spectral weights."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from functools import lru_cache
from math import pi, prod
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
from stencil import check


D = range(4)
I = np.eye(4, dtype=int)
planes = list(combinations(D, 2))


def wedge(A):
    return np.array([[A[i, k]*A[j, l]-A[i, l]*A[j, k] for k, l in planes] for i, j in planes])


def continuum(x):
    r = np.linalg.norm(x)
    ref = I-2*np.outer(x, x)/r**2
    return wedge(ref)/(pi**2*r**4)


def lattice(v, nodes=220):
    # Heat-kernel integral of exact infinite-lattice forward curls.
    # Suppress the common scale by changing heat time t=|v|^2*u/(1-u).
    u, weights = np.polynomial.legendre.leggauss(nodes)
    r2 = float(v@v)
    u = .5*(1+u)
    t = r2*u/(1-u)
    weights *= .5*r2/(1-u)**2
    @lru_cache(None)
    def G(x):
        return weights@np.prod(ive(np.abs(np.array(x))[:, None], 2*t), axis=0)
    M = np.array([[G(tuple(v+I[i]-I[j]))-G(tuple(v+I[i]))-G(tuple(v-I[j]))+G(tuple(v))
                   for j in D] for i in D])
    return np.array([[(M[i, k] if j == l else 0)-(M[i, l] if j == k else 0)-
                      (M[j, k] if i == l else 0)+(M[j, l] if i == k else 0)
                      for k, l in planes] for i, j in planes])


def lattice_test():
    defects = []
    for n in (1, 2, 4, 8):
        data = []
        for v in (np.array([5, 0, 0, 0]), np.array([3, 4, 0, 0])):
            x = n*v
            m, c = lattice(x), continuum(x)
            rel = np.linalg.norm(m-c)/np.linalg.norm(c)
            scalar = 1.5*pi**4*np.sum(m*m)*(5*n)**8
            check(abs(scalar-9) < 18/n**2 and rel < .9/n, 'separated raw lattice asymptotics')
            data.append((float(scalar), float(rel)))
            if n == 4:
                check(np.linalg.norm(m-lattice(x, 330))/np.linalg.norm(m) < 1.e-6,
                      'heat quadrature resolution')
        print('multiple, scaled scalar and relative tensor error (axis, Pythagorean)', n, data)
        defects.append(abs(data[0][0]-data[1][0]))
    check(defects[0] > .01 and defects[-1] < .04*defects[0], 'finite-resolution foil')


def cumulant(xs):
    n = len(xs)
    y = 0.
    for rest in permutations(range(1, n)):
        idx = (0,)+rest
        M = np.eye(6)
        for j in range(n):
            M = M@continuum(xs[idx[j]]-xs[idx[(j+1) % n]])
        y += 1.5*np.trace(M)
    return y


def cycles():
    rng = np.random.default_rng(5168)
    R = np.array([[.6, -.8, 0, 0], [.8, .6, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    for n in range(2, 7):
        X = rng.normal(size=(n, 4))
        C = cumulant(X)
        check(abs(C-cumulant(X@R.T)) < 1.e-14, 'rotation covariance of cycles')
        if n % 2:
            check(abs(C) < 1.e-14, 'odd scalar cumulant')
        for x in X:
            B = continuum(x)
            check(np.max(abs(continuum(R@x)-wedge(R)@B@wedge(R).T)) <
                  2.e-12*np.max(abs(B)), 'wedge transformation')
    four = Q(9)*sum(Q(1, prod(abs(i-j)**4 for i, j in zip((0,)+p, p+(0,))))
                    for p in permutations((1, 2, 3)))
    check(four == Q(169, 576), 'four-cycle rational weight')
    check(abs(cumulant(np.arange(4)[:, None]*I[0])*pi**8-float(four)) < 1.e-12,
          'off-diagonal fourth cumulant')
    print('connected collinear four-point times pi^8', four)


def spectral():
    for t in (.6, 1., 2.5):
        for p in (0., .3, 1.5, 4.):
            x = 3/(8*pi**2*t**5)*np.exp(-t*p)*((p*t)**2+3*p*t+3)
            density = lambda w: 3/(64*pi**2)*(w*w-p*p)**2*np.exp(-w*t)
            a = quad(density, p, np.inf, epsabs=1.e-14)[0]
            spatial = lambda r: 36/pi**3*r**2*np.sinc(p*r/pi)/(t*t+r*r)**4
            if p:
                smooth = lambda r: 36/pi**3*r/(p*(t*t+r*r)**4)
                b = quad(smooth, 0., np.inf, weight='sin', wvar=p, epsabs=5.e-13)[0]
            else:
                b = quad(spatial, 0., np.inf, epsabs=1.e-12, epsrel=1.e-12)[0]
            check(abs(a-x) < 1.e-10 and abs(b-x) < 1.e-10, 'Laplace and spatial transforms')
        at_zero = quad(lambda w: np.exp(-w*t)*w**7/(560*pi**4), 0., np.inf)[0]
        check(abs(at_zero-9/pi**4/t**8) < 1.e-9, 'zero-separation density')
    # Floor reflection moves a time index to -1-j, not -j. A temporal
    # plaquette changes its base by one more unit under site reflection.
    for x in [-2.7, -1.03, .01, 2.9]:
        check(np.floor(-x) == -np.floor(x)-1, 'floor seam')
    print('scalar spectral density and floor seam passed')


if __name__ == '__main__':
    lattice_test()
    cycles()
    spectral()
