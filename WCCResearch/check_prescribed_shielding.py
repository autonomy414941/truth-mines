"""Exact flat limits, lapse and shift flux cancellations for prescribed-shielding.md.

These are checks of specific formulas, not tests of the PDE stability input.
"""
from fractions import Fraction as F
from itertools import product
import sympy as s


def verify(ok, msg):
    if not ok:
        raise AssertionError(msg)


def zero(expr, msg):
    if s.expand(expr) != 0:
        raise AssertionError((msg, expr))


def gauge_terms():
    X = s.symbols('x:3')
    # Commuting derivatives of unspecified smooth functions, no parity.
    Z = [s.Function(f'Z{i}')(*X) for i in range(3)]
    f = s.Function('f')(*X)
    h = s.Matrix(3, 3, lambda i, j: Z[i].diff(X[j])+Z[j].diff(X[i]))
    p = s.hessian(f, X)
    L = sum(h[i,j].diff(X[i],X[j]) for i,j in product(range(3),repeat=2))
    L -= sum(s.trace(h).diff(x,2) for x in X)
    zero(L, 'flat shift, scalar flux')
    for i in range(3):
        D = sum(p[i,j].diff(X[j]) for j in range(3))
        zero(D-s.trace(p).diff(X[i]), 'lapse Hessian, momentum flux')
    verify(s.expand(s.trace(h)) != 0, 'nontrivial test')
    print('PASS  flat constraint identities for arbitrary shift and lapse corrections')


def boost_and_rays():
    # beta=2u/(1+u^2), gamma=(1+u^2)/(1-u^2).
    n = 0
    for u in [F(0), F(1,20), F(1,3), F(1,2), F(3,4), F(99,100),
              1-F(1,10**6), 1-F(1,10**30)]:
        beta, gamma = 2*u/(1+u*u), (1+u*u)/(1-u*u)
        eta = (1+beta)/2
        c = (eta+1)/2
        v = (1+1/c)/2
        verify(gamma**2*(1-beta**2) == 1, 'boost')
        verify(v*c < 1 and c > eta > beta, 'speed margins')
        E, P = 17*gamma, 17*beta*gamma
        verify(gamma*(E-beta*P) == 17 and gamma*(P-beta*E) == 0, 'rest frame')
        for parallel in [-4, F(-1,19), 0, F(22,7), 12]:
            xi = gamma*parallel
            tau = -beta*xi
            verify(gamma*(tau+beta*xi) == 0, 'original plane')
            verify(gamma*(xi+beta*tau) == parallel, 'original marking')
        emin = gamma*(1-beta)
        verify(emin**2 == (1-beta)/(1+beta), 'energy minimum')
        for sig, j in product([-1, 1], range(-100,101)):
            a = F(j,100)
            r0, r1 = 1/(1+sig*beta*a), 1/(1-sig*eta)
            t0, t1 = -beta*a*r0, eta*r1
            verify(0 < r0 and 0 < r1 and t1 > max(t0,0), 'transverse intersections')
            verify(r0 == 1+sig*t0 and r1 == 1+sig*t1, 'same generator')
            verify(abs(r1-r0) == t1-t0, 'null radial speed')
            L = (1-v*eta)*r1+(1-v*beta)*r0
            verify(0 < L <= 2*min(r0,r1), 'no core shortcut')
            energy = gamma*(1+sig*beta*a)
            verify(emin <= energy <= 1/emin, 'energy interval')
            # Unit normalization of the transformed Cartesian lab tangent.
            tdot, zdot = gamma*(1+sig*beta*a), gamma*(sig*a+beta)
            verify(tdot/energy == 1, 'unit energy')
            verify(zdot**2+1-a*a == tdot**2, 'null after boost')
            lab_t0 = gamma*(t0+beta*a*r0)
            lab_t1 = gamma*(t1+beta*a*r1)
            verify(lab_t0 == 0 and lab_t1 == (t1-t0)*energy, 'normalized length')
            n += 1
    # Negative controls for a null slope, a speed with no margin and an
    # incorrect reciprocal energy factor.
    verify(1-1*1 == 0, 'null plane tangent')
    verify(1-F(3,2)*F(3,4) < 0, 'failed slope margin')
    verify(emin < 1 < 1/emin and emin*emin != 1, 'reciprocal would change length')
    print('PASS ', n, 'ray, marking and causal speed tests through near-null boosts')


if __name__ == '__main__':
    gauge_terms()
    boost_and_rays()
