"""Finite checks for terminal.tex. Python 3, NumPy, SciPy and SymPy.

The optical calculation uses an exactly solvable constant-coefficient
model, with the generator and shear equations coupled. It tests the
frequency argument only, without simulating gravitational collapse.
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad
import sympy as s


def crossing():
    # g = exp(i L s) exp(-L(s^2+x^2+y^2)/2).
    # X'+X = g', B'+2 B = i L g + X. In Fourier variables:
    # Bhat = P(k) ghat with P = (i L + ik/(1+ik))/(2+ik).
    # Use both real quadratures as a two-component shear.
    for L in [32, 128, 512, 2048, 8192, 32768]:
        def P(k):
            return (1j*L+1j*k/(1+1j*k))/(2+1j*k)

        def integrand(t):
            k=L+math.sqrt(L)*t
            return abs(P(k))**2*math.exp(-t*t)
        # Integrate through twelve Gaussian widths. Angular energy = pi/L.
        v,err=quad(integrand,-12,12,epsabs=2e-13,epsrel=2e-13,limit=300)
        assert err<2e-11
        energy=math.pi/L**1.5*v
        factor=1/math.sqrt(energy)
        rescaled=energy*L**1.5
        assert abs(rescaled-math.pi**1.5)<28/L
        # Fixed smooth test exp(-ik_0 s), central angular point.
        k0=2.5
        ln_response=(math.log(abs(P(k0))*factor)+math.log(2*math.pi/L)/2
                     -(L-k0)**2/(2*L))
        assert ln_response < -L/5
        # Up to eight transverse derivatives have only polynomial cost.
        if L>=512:
            assert ln_response+4*math.log(L)<-L/3
        print("L=%5d energy*L^(3/2)=%.8f signed log magnitude=%.3f" %
              (L,rescaled,ln_response))


def differences():
    rng=np.random.default_rng(129)
    x=s.symbols('x0:4')
    for degree in range(1,8):
        rows=rng.integers(-5,6,(degree,4))
        centre=s.Matrix(rng.integers(-7,8,4).tolist())
        shifts=s.Matrix(rng.integers(-3,4,(degree,4)).tolist())

        def polynomial(y):
            return math.prod(s.Matrix(rows).multiply(y))

        summed=0
        for bits in itertools.product([0,1],repeat=degree):
            y=centre+shifts.T*s.Matrix(bits)
            summed+=(-1)**(degree-sum(bits))*polynomial(y)
        assert summed==(s.Matrix(rows)*shifts.T).per()
    print("polarization by translated finite differences through degree 7")


def quotient():
    # A finite list of side constraints. The image on exterior directions
    # can be a proper subspace, so use a right inverse on that image only.
    rng=np.random.default_rng(944)
    A=rng.normal(size=(4,9))
    B=rng.normal(size=(4,13))
    A[-1]=0
    _,_,vt=np.linalg.svd(A)
    x0=vt[-1]
    _,_,vt2=np.linalg.svd(B[-1:])
    pinv=np.linalg.pinv(A)
    for L in [1.5, 2, 3, 6]:
        y=vt2[-1]*math.exp(-L**2/2)
        x=x0*L**3-pinv@B@y
        exterior=x-pinv@A@x
        assert np.linalg.norm(A@x+B@y)<5e-12
        assert np.linalg.norm(A@exterior)<5e-12
        assert np.linalg.norm(exterior-x)<=np.linalg.norm(pinv@B,2)*np.linalg.norm(y)+5e-12
    # Rapidly decreasing sequences: the packet delta_n exp(-n) is rapid
    # in every fixed smooth seminorm. Coordinate detectors exp(n) x_n
    # have unit diagonal readings but are unbounded on x_n=exp(-n/2).
    assert all(n/2>4*math.log(n) for n in range(40,150))
    print("finite-rank side conditions and an unbounded family of smooth detectors")


if __name__=="__main__":
    crossing()
    differences()
    quotient()
