"""Small mass and small magnetic field diagnostics.
The test operator has the universal lowest symbols, without the higher
terms of a Wilson Schur complement. See check_flux_noise for that kernel.
"""
from math import exp,pi,log,sqrt
import numpy as np
import mpmath as mp
from fractions import Fraction as F


def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def coefficients():
    # In four dimensions, spherical average of p12^2/r^2 is 1/2.
    # Entries give the scalar second derivative of log, the vector
    # second derivative and their subtractions before the sphere factor.
    scalar=1-F(4,3)*F(1,2)
    vector=4*scalar-8
    gauge=vector/2-scalar
    massive=-(vector-scalar)/2
    need((scalar,vector,gauge,massive)==(F(1,3),F(-20,3),F(-11,3),F(7,2)))
    relative=-massive/(2*gauge)
    need(relative==F(21,44))
    diff=relative-F(51,121)
    need(diff==F(27,484) and diff>0)
    print("orbit, vector, gauge, massive, relative, excess",
          *(str(x) for x in (scalar,vector,gauge,massive,relative,diff)))


def ordinate(A,r):
    # Integrate on the log t axis, with s=sum 2(1-cos(p_i)).
    # Here J_0,J_1 are scaled modified Bessel functions.
    mp.mp.dps=28
    x,w=np.polynomial.legendre.leggauss(r)
    u=(np.arange(-20,48)[:,None]+.5+.5*x).ravel()
    t=np.exp(u)
    y=np.tile(.5*w,68)
    J0,J1=[np.array([float(mp.besseli(j,2*mp.mpf(v))*mp.exp(-2*mp.mpf(v)))
                     for v in t]) for j in (0,1)]
    spin=8*y*t**2*4*J0**4
    scalar=8*y*t**2*J0**2*J1**2/3
    mass=np.exp(-t[None,:]/A[:,None])
    true=mass@(spin-1.5*scalar)
    wrong=mass@(spin-2*scalar)
    return true,wrong


def quadrature():
    A=4.**np.arange(2,21,2)
    x,y=ordinate(A,10)
    z,_=ordinate(A,17)
    need(np.max(abs(x-z))<1.e-9)
    slope=np.diff(z)/np.diff(np.log(A))
    ratio=7/(4*pi*pi)
    need(abs(slope[-1]-ratio)<1.e-8,slope)
    r=z-ratio*np.log(A)
    need(abs(r[-1]-r[-3])<1.e-8)
    wrong=np.diff(y)/np.diff(np.log(A))
    need(abs(wrong[-1]-ratio)>.004)
    print("last three slopes",*(float(v) for v in slope[-3:]),
          "limit",ratio)
    print("remainder",float(r[-1]),"wrong scalar count",float(wrong[-1]))


def oscillator():
    worst=0
    for m in (16,32,64,128,256,512):
        # qF=2pi/m at terminal flux F=pi/m. Use m times an
        # even period for flux quantization on the real torus.
        theta=2*pi/m
        X=np.arange(m)
        A=np.roll(np.eye(m),-1,axis=0)
        B=np.diag(np.exp(1j*theta*X))
        need(np.max(abs(A@B-np.exp(1j*theta)*B@A))<1.e-12)
        P=(A-A.T)/(2j)
        Q=(B-B.conj())/(2j)
        S=(4*np.eye(m)-A-A.T-B-B.conj()).real
        C=P@Q-Q@P
        E,V=np.linalg.eigh(S)
        lam=E[0]
        need(lam>=abs(np.vdot(V[:,0],C@V[:,0]))-1.e-12)
        u=np.exp(-theta*np.minimum(X,m-X)**2/2)
        u/=np.linalg.norm(u)
        eta=u@S@u
        need(abs(lam/theta-1.)<theta and abs(eta-lam)<theta**2)
        need(lam>0 and lam-2*theta<0)
        # Critical extra variance for the lowest charged vector.
        critical=1/(2*theta-lam)
        need(abs(critical*theta-1.)<theta)
        need((.92/critical+(lam-2*theta))<0 and
             (1.08/critical+(lam-2*theta))>0)
        # A spinless replacement has no negative mode at any mass.
        need(lam+.92/critical>0)
        worst=max(worst,abs(critical*theta-1)/theta)
    print("Harper tests through m=512; ratio",critical*theta,
          "worst scaled error",worst)


def schedule():
    c=11/(3*pi*pi)
    alpha=51/121
    b0=6.
    def run(j):
        return b0+c*log(2)*j+alpha*c*log(1+j)
    unit=8.
    limit=sum(4.**(-r)/(unit*run(r)) for r in range(100))
    data=[]
    for K in (8,16,64,256,1024,4096):
        b=run(K)
        a=sum(4.**(-r)*(b/run(r)-1)/unit for r in range(min(100,K)))
        need(0<limit-a/b<2/(unit*b))
        data.append((b,a))
    print("per-bare-coupling variance",a/b,"limit",limit,
          "log coefficient shift",(-7/(4*pi**2)+alpha*c))


if __name__=="__main__":
    coefficients()
    quadrature()
    oscillator()
    schedule()
