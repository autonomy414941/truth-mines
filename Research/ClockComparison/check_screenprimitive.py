"""Exact jet checks for screenprimitive.tex, in oriented frames."""
from fractions import Fraction as Q
from random import Random
import numpy as np

random = Random(780619314)
J = np.array([[0, -1], [1, 0]])
Id = np.eye(2, dtype=int)


def n():
    return Q(random.randint(-13, 13), random.randint(1, 9))


def v():
    return np.array([n(), n()])


def m():
    x, y, z = n(), n(), n()
    return np.array([[x, y], [y, z]])


def christoffel(dg, inv):
    t = (dg+dg.swapaxes(0, 1)-dg.transpose(1, 2, 0))/2
    return t @ inv


def spin(dg, de):
    gamma = christoffel(dg, Id)
    return de[:, 1, 0]+gamma[:, 0, 1]


def check():
    # Arbitrary first angular derivatives of the metric and frame.
    alpha, z = v(), v()
    H = m()
    a = 1+abs(n())
    chi = a*H
    dg = np.array([m(), m()])
    de = np.array([-dg[i]/2+alpha[i]*J for i in range(2)])
    w = spin(dg, de)
    # Differentiate the induced graph metric and the parallel frame
    # after the change of level by V_i = -Z_i/a.
    gd = np.array([dg[i]-2*z[i]*H for i in range(2)])
    ed = np.array([de[i]+z[i]*H for i in range(2)])
    wg = spin(gd, ed)
    assert (J@wg == J@w+(H.trace()*Id-H)@z).all()
    assert (np.array([ed[:, :, i].trace() for i in range(2)])
            +np.array([s.trace()/2 for s in gd]) == -J@wg).all()

    # The v derivative, in normal angular coordinates so that Gamma=0.
    # Include d_v d_i E = -d_i chi - chi d_i E.
    dchi = np.array([m(), m()])
    orient = np.array([b*J for b in alpha])
    dc = christoffel(2*dchi, Id)
    dspin = np.array([(2*chi@orient[i]-dchi[i]-chi@orient[i])[1, 0]
                      +dc[i, 0, 1]-(chi[:, 1]@orient[i][:, 0])
                      for i in range(2)])
    div = dchi[0, 0]+dchi[1, 1]
    dtr = np.array([s.trace() for s in dchi])
    assert (J@dspin == div-dtr).all()
    xi, nu, p = v(), v(), v()
    th = H.trace()
    mv = chi.trace()*Id-2*chi
    xiv = div-dtr+chi.trace()*nu
    dth = -a*(H*H).sum()
    dmp = J@dspin-mv@xi-xiv+(th*mv+dth*Id)@p+th*a*(xi+nu)
    assert (dmp == 2*chi@(xi-H@p)).all()

    # Cut derivatives of log k with arbitrary Hessian, at g(L,N)=-1.
    P, A, h, mu = v(), n(), 1+abs(n()), 1+abs(n())
    q = (P@P+mu/h**2)/2
    k = h*q
    R, D = xi@P-q*A, xi-H@P/q
    tnl, tel = n(), v()
    nk, ek = tnl+h*xi@P-k*A, tel+h*H@P-k*xi
    assert nk/k == R/q+tnl/k
    assert ((ek-P*nk)/k == -D-P*R/q+(tel-P*tnl)/k).all()
    return abs(R), sum(abs(t) for t in wg)


if __name__ == "__main__":
    s = [check() for i in range(250)]
    print("250 exact graph connection, variation, remainder and speed tests")
    print("largest residual variable and sum of connection magnitudes",
          float(max(x for x, y in s)), float(max(y for x, y in s)))
