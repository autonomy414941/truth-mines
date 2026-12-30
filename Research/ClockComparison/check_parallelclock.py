"""Exact algebra for the parallel frame and a moving time cut."""
from fractions import Fraction as Q
from random import Random
import numpy as np


rng = Random(88927)
I = np.eye(2, dtype=object)
J = np.array([[0, -1], [1, 0]], dtype=object)


def val():
    return Q(rng.randint(-16, 16), rng.randint(1, 12))


def pair():
    return np.array([val(), val()], dtype=object)


def symmetrize(U):
    return (U+U.T)*Q(1, 2)


def sym():
    return symmetrize(np.stack([pair(), pair()]))


def tf(U):
    return symmetrize(U)-I*(Q(1, 2)*U.trace())


def algebra():
    H, K, Kt = sym(), sym(), sym()
    r, p, xi, om = (pair() for _ in range(4))
    A = val()
    Dr = np.stack([pair(), pair()])
    z = J@om-xi
    Z = p+r
    theta = H.trace()
    P = A-2*xi@r+r@H@r
    alpha = xi-H@r
    cov = Dr+np.outer(om, J@r)
    M = K-cov+np.outer(alpha, r)+(r@r)*Q(1, 2)*H
    S = tf(M)
    assert np.array_equal(S, tf(K)-tf(Dr)-tf(np.outer(z+theta*r*Q(1, 2), r)))
    omp = om-H@J@r
    omt = om-H@J@Z
    assert np.array_equal(J@omt, alpha-H@p+z+theta*Z)
    dp = (M+np.outer(alpha-H@p, p)+(p@p)*Q(1, 2)*H
          -Kt-np.outer(omp, J@p))
    assert np.array_equal(Kt, M+np.outer(alpha, p)-dp-np.outer(omt, J@p)
                          -(p@p)*Q(1, 2)*H)
    leading = -A+2*xi@Z-Z@H@Z
    assert leading == -P+2*alpha@p-p@H@p
    assert leading == (dp.trace()-P-M.trace()-(z+theta*r)@p
                       -theta*(p@p)/2+Kt.trace())
    assert np.array_equal(tf(dp), S-tf(Kt)-tf(np.outer(z+theta*r+theta*p*Q(1, 2), p)))
    # Include arbitrary two-plane vacuum curvature at a point.
    rho, tau = val(), val()
    LM = -rho*Q(1, 2)*I+tau*J-H@M
    LP = rho-alpha@alpha
    assert LP+LM.trace() == -alpha@alpha-(H@M).trace()
    assert np.array_equal(tf(LM), -tf(H@M))
    return abs(leading)


if __name__ == "__main__":
    print("500 parallel and cut identities", float(max(algebra() for _ in range(500))))
