"""Jet checks for the two complementary section currents."""
from fractions import Fraction as Q
from random import Random
import numpy as np

rng = Random(77140024)
I = np.eye(2, dtype=int)


def number():
    return Q(rng.randint(-7, 7), rng.randint(1, 7))


def positive():
    return abs(number())+1


def vec():
    return np.array([number(), number()])


def sym():
    a, b, c = number(), number(), number()
    return np.array([[a, b], [b, c]])


def sq(a):
    return (a*a).sum()


def dot(a,b):
    return (a*b).sum()


def jet():
    a, h, mu = positive(), positive(), positive()
    A, phi, gauss = number(), number(), number()  # N log a, V log a
    xi, nu, p = vec(), vec(), vec()
    H, K = sym(), sym()
    th, kap = H.trace(), K.trace()
    q = (sq(p)+mu/h**2)/2
    z = p/q
    # Omit the bounded coordinate Hessian terms and compute speeds.
    B = q*A+dot(nu-xi,p)-dot(K@p,p)
    C = -q*A+2*dot(xi,p)-dot(H@p,p)/q
    dloga = phi/a+q*A-dot(nu+xi,p)
    U, W = nu-K@p, xi-H@z
    assert B+C == dot(U+W,p)
    fin = q*(sq(K)-kap**2)+sq(nu)-kap*phi/a-2*dot((K-kap*I)@p, nu)
    fout = (sq(H)-th**2)+q*(sq(xi)-th*A)-2*dot((H-th*I)@p,xi)
    assert fin == sq(U)+mu*(sq(K)-kap**2)/(2*h**2)+kap*(B-dloga)
    assert fout == q*sq(W)+mu*(sq(H)-th**2)/(2*h**2*q)+th*C
    # Trace the angular cut in transported coordinates.  At the chosen
    # point the ambient angular Christoffel symbols vanish.  F=e-pN.
    r, TT, TNN = 1/h, sym(), number()
    Dp = (H+q*K-np.outer(xi+K@p,p)-np.outer(p,xi+K@p)
          +np.outer(p,p)*A+r*TT)
    connection_p = sq(p)*K-np.outer(K@p,p)-np.outer(p,K@p)
    divp = (Dp-connection_p).trace()
    assert (2*h*(dot(xi,p)-q*A)
            == h*(th+(q-sq(p))*kap-divp)+TT.trace()-mu*r*A)
    # N mu = 2 Hess(t)(N,X).  Keep the exact derivative terms.
    TNX = number()
    Dr = -r*A-r*r*TNN
    Dmur = 2*TNX*r+mu*Dr
    assert mu*r*A == -Dmur+2*TNX*r-mu*r*r*TNN
    # Check conservation by direct differentiation of the quadratic terms
    # in a moving metric at an orthonormal point. The variables X,Y
    # stand for derivatives in the two unnormalized null directions.
    def div_test(K, chi, nu, xi, A, V, NV):
        Dnu = np.array([vec(), vec()])
        divK, dk = vec(), vec()
        kap, Theta = K.trace(), chi.trace()
        VK = (a*((Dnu+Dnu.T)/2+np.outer(nu,nu)-gauss*I/2)
              +K@chi+chi@K-(Theta*K+kap*chi)/2)
        Nnu = divK-dk+kap*xi
        Vkap = VK.trace()-2*dot(K,chi)
        # derivative of the v component
        first = ((Theta-V)*(sq(K)-kap**2)+2*dot(K,VK-2*chi@K)-2*kap*Vkap)/a
        # derivative of the N component, Raychaudhuri for kappa/a
        second = (kap*sq(nu)-2*dot(K@nu,nu)+2*dot(Nnu,nu)
                  -((kap**2-sq(K))*V+kap*NV)/a)
        third = -2*(dot(K-kap*I,Dnu)+dot(divK-dk,nu))
        return first+second+third
    NV = a*(gauss-dot(K,H)+kap*th+2*dot(xi,nu)-sq(nu))
    VN = NV+a*(sq(nu)-sq(xi))
    assert not div_test(K,a*H,nu,xi,A,phi,NV)
    assert not div_test(a*H,K,xi,nu,phi,A,VN)
    return max(abs(fin),abs(fout)), min(fin,fout)


if __name__ == '__main__':
    ff = [jet() for i in range(216)]
    print("216 two-sided exact rational flux and vacuum divergence checks",
          float(max(x for x,y in ff)), sum(y<0 for x,y in ff), "jets with negative flux")
