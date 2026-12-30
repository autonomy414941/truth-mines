"""Finite tests for the stochastic curvature-metric estimate.
Spherical moments by deterministic quadrature. Numerical values are not
used as bounds in the proof."""
import numpy as np
from scipy.special import roots_legendre, ive
from stencil import check, qmul, adj, unit, ONE


def spherical():
    z, w = roots_legendre(480)
    r = np.pi*(1+z)/2
    c = np.cos(r)
    s = np.sin(r)
    # At a pole the direction of the stabilizing rotations is immaterial.
    # For f(y)=y_3 the gradient is cos(r)*e_3+y cross e_3.
    for k in [0., .25, 1., 3., 10., 40., 200., 1000., 5000.]:
        W = w*s*s*np.exp(k*(c-1.))
        W /= W.sum()
        E = lambda f: W@f
        b = E(c)
        true = ive(2, k)/ive(1, k) if k else 0.
        check(abs(b-true) < 1.e-12, 'Bessel mean')
        J = E((c-b)**2+(2./3)*s*s)
        check(abs(2*b-k*(2./3)*E(s*s)) < 5.e-11, 'Lie integration')
        check(k*J >= 2*b*b-2.e-10, 'variance loss')
        # Radial response by testing f=cos(l*r); its polar average
        # has derivative entirely orthogonal to any constant left velocity.
        for l in [1, 2, 6, 20, 100]:
            f = np.cos(l*r)
            h = k*E((c-b)*f)
            d2 = E((l*np.sin(l*r))**2)
            check(h*h <= (np.pi**2)*k*k*E((c-b)**2)*d2+1.e-12, 'radial response')
        if k >= 1:
            print('precision, gradient loss, radial score variance',
                  k, round(k*J/(b*b), 8), round(k*k*E((c-b)**2), 8))
    check(abs(k*J/(b*b)-2.) < .002, 'optimal leading Jensen loss')
    check(abs(k*k*E((c-b)**2)-1.5) < .002, 'radial variance limit')
    # In the short-mean regime a bounded polar derivative would be false.
    # d/dM E Y = k I/4 at zero mean.
    for k in [1., 100., 1.e4]:
        d = 1.e-5/k
        val = ive(2, k*d)/ive(1, k*d)/d
        check(abs(val-k/4) < 1.e-10*k, 'short mean cost')
    print('short-mean derivative grows linearly in precision')


def smearing():
    # The linearization of the averaged translated curvature is a curl.
    # On a box of side L, interior edges cancel pairwise.
    for d in [3,4]:
        for L in [1, 2, 4, 8, 16]:
            a = np.zeros((L+1,)*d+(d,), dtype=np.int16)
            box = (slice(0, L),)*d
            for mu, nu in [(0,1), (1,0)]:
                sign = 1 if mu == 0 else -1
                q = list(box)
                q[nu] = slice(1, L+1)
                a[box+(mu,)] += sign
                a[tuple(q)+(mu,)] -= sign
            n = (a.astype(float)**2).sum()
            check(n == 4*L**(d-1), 'boundary variance')
            check(abs(n/L**(2*d)-4./L**(d+1)) < 1.e-12, 'smeared variance')
    print('smeared plaquette linear variance 4/L^(d+1) per color')


def holonomy():
    # Exact mean test by independent centrally symmetric S^3 innovations.
    # On each link average 6 equal-angle rotations, resolving cancellations
    # even in the repeated transport to the plaquette base.
    axis = np.vstack([np.eye(3), -np.eye(3)])
    rng = np.random.default_rng(118)
    P = unit(rng.normal(size=(4,4)))
    M = qmul(qmul(P[0],P[1]), adj(qmul(P[3],P[2])))
    r = .31
    S = np.concatenate([np.full((6,1), np.cos(r)), np.sin(r)*axis], axis=1)
    p = qmul(S[None, :, :], P[:, None, :])
    F = qmul(qmul(p[0, :, None, None, None], p[1, None, :, None, None]),
             adj(qmul(p[3, None, None, None, :], p[2, None, None, :, None])))
    check(abs(F.mean(axis=(0,1,2,3))-np.cos(r)**4*M).max() < 1.e-13, 'plaquette mean')
    # Returning along the same edge is strongly correlated; replacing
    # independent factors by their means would introduce order 1/kappa.
    R = qmul(p[0], adj(p[0])).mean(axis=0)
    check(np.max(abs(R-ONE)) < 1.e-14 and 1.-np.cos(r)**2 > .09, 'repeated edge')
    print('independent factors pass and repeated-transport shortcut fails')


def cone_test():
    # For a fine grid of dimension d the cost of losing one full level
    # is k^2*(m/a)^(2d-2) in units of the final normalized gradient.
    for d in [3, 4]:
        for k in [1, 2, 10, 40, 100]:
            B = 2.**k*(k+1)**2
            m = 2.**k
            v = 0.
            for j in range(k):
                a = 2.**j
                h = (1+np.log(B))*a/B+((1+j)*a/B)**2
                v += h
                loss = np.log(B**2)+(2*d-2)*np.log(m/a)-20*np.log(B)
                check(loss < -6*np.log(B), 'bad-gradient tails')
            check(v < 4.*((1+np.log(B))*m/B+((1+k)*m/B)**2),
                  'geometric sum of gradient penalties')
    print('normalized propagation and exceptional-volume estimates passed')


if __name__ == '__main__':
    spherical()
    smearing()
    holonomy()
    cone_test()
