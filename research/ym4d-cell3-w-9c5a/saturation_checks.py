"""Entropy-Fisher comparisons and a rational information lower bound."""
from fractions import Fraction as Q
from math import factorial, log, pi
import numpy as np
from scipy.integrate import quad
from stencil import check


def margin():
    # The central continuum alias plus Jensen. Use pi<22/7 and the
    # positive series lower bound on e. log(1+x)>=x-x^2/2 at x>=0.
    p = Q(22, 7)
    e = sum(Q(1, factorial(i)) for i in range(9))
    a = Q(18)*(e/p)**16/p**4
    c = Q(9, 2)*(a-a*a/2)
    check(0 < a < 1 and c > Q(806, 10000), 'certified information excess')
    print('rational lower bound at gamma=8', float(c))
    t = quad(lambda x: log(np.sinc(x/(2*pi))), 0, pi)[0]/pi
    check(abs(t-(1-log(pi))) < 1.e-13, 'sinc average')


def compare():
    from scipy.stats import qmc
    from information_checks import coeffs
    q = pi*qmc.Sobol(4, scramble=True, seed=195).random_base2(13).T
    s = (2*np.sin(q/2))**2
    x = np.cos(q)
    noise = np.zeros_like(x)
    for a, b, c, d, e, t in coeffs(28):
        U = d+2*e*x
        noise += (t/8)*(a+2*b*x+2*c*(2*x*x-1))*(U.prod(axis=0)/U)
    r = np.sinc(q/(2*pi))
    lower = (3*8/pi**2)*np.prod(r**4, axis=0)/np.sum(q**2, axis=0)
    bare = np.prod(r**4, axis=0)*r**2/np.sum(q**2, axis=0)
    check(np.min(bare/noise-lower) > 0, 'alias lower bound')
    def det(E):
        return E.prod(axis=0)*np.sum(s/E, axis=0)
    y = 1.5*np.log(det(bare+noise)/det(noise))
    check(np.min(y-4.5*np.log1p(lower)) > 0, 'information comparison')
    print('central-alias diagnostic only, mean information', float(y.mean()))
    # A longitudinal gauge freedom invalidates the four-by-four determinant
    # of the precision and changes the spatial cofactor.
    for k in range(85):
        E = bare[:, k]+noise[:, k]
        h = np.expm1(1j*q[:, k])
        D = np.column_stack((-h[1:], h[0]*np.eye(3)))
        P = np.diag(1/E)-np.outer(h/E, (h/E).conj())/np.vdot(h, h/E)
        a = np.linalg.det(P[1:, 1:])
        b = np.linalg.det(D@np.diag(E)@D.conj().T)
        check(abs(np.linalg.det(P)) < 2.e-10 and abs(a*b-s[0, k]**3) < 2.e-10,
              'temporal and spatial log determinants')
        check(abs(a-s[0, k]/det(bare+noise)[k]) < 2.e-10, 'spatial cofactor formula')


def conditional_stam():
    # A mixture with an unobserved shift. Compare true Fisher via integration
    # with the Jensen upper bound using the observed branch.
    x = np.linspace(-22, 22, 90001)
    w = np.array([.43, .57])
    mu, width = np.array([-2., 1.]), np.array([.4, 1.4])
    z = x[:, None]-mu
    p = w*np.exp(-.5*(z/width)**2)/(width*np.sqrt(2*pi))
    d = np.sum(-z*p/width**2, axis=1)
    prob = p.sum(axis=1)
    J = (x[1]-x[0])*np.sum(d*d/prob)
    h = -(x[1]-x[0])*np.sum(prob*np.log(prob))
    h_cond = w@(.5*np.log(2*pi*np.e*width**2))
    J_cond = w@(1/width**2)
    check(J < J_cond and h > h_cond, 'conditioning price')
    check(h_cond > .5*log(2*pi*np.e/J_cond) and h > .5*log(2*pi*np.e/J),
          'entropy Fisher direction')
    # Rare probability times large unscaled entropy cannot generally be
    # thrown away before subtracting the exact dimension term.
    for k in (2, 10, 100, 10000):
        eps = 1./k
        check(eps*(k*k) >= k-.1 and eps*abs(log(eps)) < .5, 'tail normalization')
    print('mixture entropy, entropy bound, conditional entropy, Jensen bound',
          h, .5*log(2*pi*np.e/J), h_cond, .5*log(2*pi*np.e/J_cond))


if __name__ == '__main__':
    margin()
    compare()
    conditional_stam()
