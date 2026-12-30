"""Test the angular decomposition against unreduced vacuum equations."""
from fractions import Fraction as Q
from random import Random
import numpy as np

R = Random(63114)
I = np.eye(2, dtype=int)
J = np.array([[0, -1], [1, 0]])


def n():
    return Q(R.randint(-11, 11), R.randint(1, 8))


def v():
    return np.array([n(), n()])


def m():
    x, y, z = n(), n(), n()
    return np.array([[x, y], [y, z]])


def sym(D):
    return (D+D.T)/2


def tf(M):
    return M-M.trace()/2*I


def prod(v, w):
    return sym(np.outer(v, w))


def test():
    a, K, H, Gauss = abs(n())+1, m(), m(), n()
    kp, th, chi = K.trace(), H.trace(), a*H
    big = chi.trace()
    xi, omega, nu, s = v(), v(), v(), v()
    z = J@omega-xi
    # U = a nu. E_i derivatives ordinary in the moving frame.
    dnu = np.array([v(), v()])
    Dnu = dnu+np.outer(omega, J@nu)
    U = a*nu
    dU = a*dnu+np.outer(a*(xi+nu), nu)
    # Full equations in angular coordinates
    Kcoordprime = (a*(sym(Dnu)+np.outer(nu, nu)-Gauss/2*I)
                   +K@chi+chi@K-(big*K+kp*chi)/2)
    # Project on the frame parallel along v
    Kprime = Kcoordprime-K@chi-chi@K
    aprime = a*(Gauss+kp*th-(K*H).sum()+2*xi@nu-xi@xi)
    assert Kprime.trace() == a*(Dnu.trace()+nu@nu-Gauss)-kp*big
    # Frame components of M z differentiated from the density law
    # (M z)' = 2 M chi xi - M theta d_x a.
    raw = 2*chi@xi-th*a*(xi+nu)
    zprime = raw-(big*I-chi)@z
    thprime = -a*(H*H).sum()
    vp = chi@s-a*xi
    sp = U+vp
    # Independent density law in coordinates with gamma=I at this point
    prodprime = zprime+thprime*s+th*sp+(big*I-chi)@(z+th*s)
    assert (prodprime == 2*(chi-big*I)@xi+2*(th*chi-chi@chi/a)@s).all()
    Wprime = (prod(zprime, s)+prod(z, sp)
              +thprime/2*prod(s, s)+th*prod(s, sp))
    err = prod((chi-big*I)@z+(2*chi-big*I)@xi, s)+thprime/2*prod(s, s)
    err += prod(z, vp)+th*prod(s, vp)
    assert (Wprime == prod(z, U)+err).all()
    det = dU[0, 0]*dU[1, 1]-dU[0, 1]*dU[1, 0]
    g2 = (dU*dU).sum()
    assert dU.trace()**2+(dU[1, 0]-dU[0, 1])**2 == g2+2*det
    assert 2*(tf(sym(dU))**2).sum() == g2-2*det
    A = aprime+Kprime.trace()+Wprime.trace()
    S = tf(Kprime-Wprime)
    assert A == dU.trace()-(chi*K).sum()-a*(xi@xi)+err.trace()
    assert (S == tf(sym(dU)-(big*K+kp*chi)/2-err)).all()
    return abs(A), S[0, 0]


if __name__ == "__main__":
    cases = [test() for _ in range(480)]
    print("480 exact tests in rotating orthonormal frames")
    print("peak magnitude and negative spin component count",
          float(max(x for x, y in cases)), sum(y < 0 for x, y in cases))
