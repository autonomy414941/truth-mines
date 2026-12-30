"""Directional angle and clock identities in exact rational frames."""
from fractions import Fraction as Q
from random import Random
import numpy as np

rand = Random(714443)
J = np.array([[0, -1], [1, 0]], dtype=int)


def number():
    return Q(rand.randint(-8, 8), rand.randint(1, 6))


def vec():
    return np.array([number(), number()])


def sym():
    x, y, z = number(), number(), number()
    return np.array([[x, y], [y, z]])


def check():
    a, h, mu = abs(number())+1, abs(number())+1, abs(number())+1
    # Rational rotations give unit p, j without floating point.
    r, m = number(), abs(number())+1
    p = np.array([1-r*r, 2*r])/(1+r*r)
    j = J@p
    w = m*p
    k = (m*m+mu)/(2*h)
    P, Z, q = w/h, w/k, k/h
    K, H, T = sym(), sym(), sym()
    xi, nu, rot, A = vec(), vec(), vec(), number()
    th, kap = H.trace(), K.trace()
    remainder = J@rot-xi
    DW = h*H+k*K+T
    dw = DW-np.outer(rot, J@w)
    phase = dw@j/m
    assert m*(j@phase) == h*(j@H@j)+k*(j@K@j)+j@T@j+w@(xi+remainder)
    # No clock Hessian in B,C here. Keep it in the angular equation.
    B = k*A+w@(nu-xi)-h*P@K@P
    C = -k*A+2*xi@w-h*P@H@P/q
    lam = (m*m)/(h*k)
    cut = h*th+h*(q-P@P)*kap+(nu-xi)@w
    err = (-h*th-h*(q-P@P)*kap
           -lam*(k*kap+h*th+j@T@j)
           +(2-lam)*(xi@w)-lam*(remainder@w))
    assert B+C == cut+lam*m*(j@phase)+err
    # Change only lower derivative data of the lapse.
    assert B+C == k*((nu+xi-K@P-H@Z)@Z)
    # Relative outgoing velocity. Angular time in the parallel frame.
    shift, target = vec(), vec()
    # Commute coordinate derivatives and differentiate E_i as well.
    dkdx = H@w - k*xi + k*target/a
    dw_dv = -a*H@w + k*a*(nu+xi) + a*dkdx
    zprime = dw_dv/k  # omit the common LL Hessian term here
    assert (zprime == a*nu+target).all()
    shiftprime = a*H@shift+a*(nu-xi)
    assert (zprime-shiftprime == -a*H@shift+a*xi+target).all()
    return abs(B+C), j@phase


if __name__ == "__main__":
    samples = [check() for _ in range(320)]
    print("320 exact angular and clock tests")
    print("peak speed derivative and positive signed turning count",
          float(max(a for a, b in samples)), sum(b > 0 for a, b in samples))
