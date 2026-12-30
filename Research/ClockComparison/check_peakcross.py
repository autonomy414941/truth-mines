"""Independent algebra and scale checks for gaugeintervals, compactloc, peakcross.

No discretization proves the analytic estimates or generic formation.
"""
from fractions import Fraction as Q
from math import exp, log, log1p, sqrt, isclose
from random import Random
import numpy as np


rng = Random(12142026)
J = np.array([[0, -1], [1, 0]], dtype=object)
I = np.array([[1, 0], [0, 1]], dtype=object)


def num():
    return Q(rng.randint(-25, 25), rng.randint(1, 10))


def pair():
    return np.array([num(), num()], dtype=object)


def matrix():
    return np.stack((pair(), pair()))


def tf(T):
    return Q(1, 2)*(T+T.T-T.trace()*I)


def norm2(M):
    return (M*M).sum()


def algebra():
    r, xi, om, beta = pair(), pair(), pair(), pair()
    h, k, D = matrix(), matrix(), matrix()
    H, K = h+h.T, k+k.T
    theta = H.trace()
    z = J@om-xi
    b = z+theta*Q(1, 2)*r
    psi = b-J@beta
    M = (K-D-np.outer(om, J@r)+np.outer(xi-H@r, r)
         +Q(1, 2)*(r@r)*H)
    gauged = D+np.outer(psi, r)+np.outer(beta, J@r)
    assert np.array_equal(tf(gauged), tf(D+np.outer(b, r)))
    assert np.array_equal(tf(M), tf(K-gauged))
    rem = (np.outer(psi+xi, r)+np.outer(J@(psi+xi-theta*r*Q(1, 2)), J@r)
           -np.outer(H@r, r)+Q(1, 2)*(r@r)*H)
    assert np.array_equal(M, K-gauged+rem)

    # Partial derivatives of the scalar translation at the later top.
    r0, D0 = pair(), matrix()
    t = r-r0
    Ms = (K-(D-D0)-np.outer(om, J@t)+np.outer(xi-H@t, t)
          +Q(1, 2)*(t@t)*H)
    delta = D0+np.outer(z+theta*(r+t)*Q(1, 2), r0)
    assert np.array_equal(tf(Ms-M), tf(delta))
    det = D[0, 0]*D[1, 1]-D[1, 0]*D[0, 1]
    assert norm2(D) == 2*norm2(tf(D))+2*det

    # Unit Minkowski inverse metric, null dv=(a0,a0,0,0).
    a0, x, y, z0 = 1+abs(num()), -1-abs(num()), num(), num()
    a = -1/(a0*x)
    p2 = x*x+y*y+z0*z0
    q = a*p2/2
    assert -(q*a0)**2+(x+q*a0)**2+y*y+z0*z0 == 0
    assert -a0*q*a0+a0*(x+q*a0) == -1/a
    tangent = [num(), num(), num()]
    speed2 = sum(i*i for i in tangent)
    assert -q+sum(i*j for i, j in zip([x, y, z0], tangent)) <= speed2/(2*a)

    # Signed integration by parts under a change of frame on overlapping bands.
    Z, u, v = pair(), num(), num()
    frames, deriv = (r, r0, pair()), (u, v, -u-v)
    assert sum(t*(Z@(Z-f)) for t, f in zip(deriv, frames)) == -sum(
        t*(Z@f) for t, f in zip(deriv, frames))


def eta(x):
    t = max(0., min(1., 2*x-1))
    return t*t*(3-2*t)


def prim(x):
    # Exact primitive of eta(x) dx/x normalized at 1/2 on the cubic segment.
    if x <= .5:
        return 0.
    if x >= 1:
        return prim_one + log(x)
    return (-16/3*(x**3-.125)+18*(x*x-.25)-24*(x-.5)+5*log(2*x))


prim_one = -16/3*.875+18*.75-12+5*log(2.)


def radial():
    n = 0
    for _ in range(20000):
        # Divide y by D_* and both P and yw by d. Keep both transitions.
        y = exp(rng.uniform(-16, 20))
        k = exp(rng.uniform(-25, 4))
        b = k*(1+y)
        w = eta(b)/(1+y)
        P = prim(b)-prim(k)
        Pt = eta(b)-eta(k)
        assert w <= min(1., 2*k)+1e-14
        assert y*w <= 1
        assert P*P <= 5*y*w*(1+log1p(y)**2)+1e-20
        assert Pt*Pt <= 31*y*w*(k <= 1)+1e-20
        if .505 < b < .995 or .505 < k < .995:
            n += 1
            eps = 1e-5
            val = lambda r, t: prim(r*(1+t))-prim(r)
            Py_fd = (val(k, y+eps)-val(k, y-eps))/(2*eps)
            Pt_fd = (val(k*exp(eps), y)-val(k*exp(-eps), y))/(2*eps)
            assert isclose(Py_fd, w, abs_tol=1e-8)
            assert isclose(Pt_fd, Pt, abs_tol=1e-8)
    assert n > 500
    return n


def scales():
    h, r, t = Q(3, 4), Q(1, 2), Q(1, 4)
    alpha = t*h
    assert t/h == Q(1, 3) and alpha == Q(3, 16)
    assert r*h > t and r*(1-h)+t == Q(3, 8) < Q(1, 2)
    assert alpha+t*(1-h) == t
    assert (1-alpha)+alpha-1 == 0
    # Countertest to using sum c_j < infinity. Height 1/d on 1/j^2 of a band.
    # Include the full tail from earlier bands in the bound on theta.
    b, total_b, total_E, total_c = 0., 0., 0., 0.
    ratios = []
    for j in range(1, 2**16+1):
        c = 1/j
        b = b/2+c*c
        total_b += b
        total_E += (1+j)*b
        total_c += c
        if j in (256, 4096, 65536):
            ratios.append(total_E/j)
    assert total_b < 3.3 and total_c > 11
    assert ratios[-1] < .0005 and ratios[1] < .1*ratios[0]
    # Very sparse bad bands can make (1+j)b_j large.
    idx = [2**i for i in range(1, 41)]
    assert idx[-1]/40**2 > 1e8
    assert sum(j/i**2 for i, j in enumerate(idx, 1))/idx[-1] < .002
    return ratios


if __name__ == "__main__":
    for _ in range(600):
        algebra()
    print("600 exact gauge, translation, barrier and partition tests")
    print("20000 radial samples including", radial(), "derivative comparisons")
    print("mean losses under spike profiles", scales())
