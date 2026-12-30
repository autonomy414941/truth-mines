"""Finite magnetic symbol and pin-mode tests (synthetic kernels).
Includes fourth-order symbols that do not commute with the Laplacian.
"""
from math import pi,sqrt,sin
import numpy as np
from line_lab import star

rng=np.random.default_rng(84222)


def need(v,*data):
    if not v:
        raise ArithmeticError(data)


def near(a,b):
    e=np.max(abs(a-b))
    need(e<4.e-10,e)


def matrices(m):
    h=2*pi/m
    U=np.roll(np.eye(m),-1,axis=0)
    V=np.diag(np.exp(1j*h*np.arange(m)))
    def T(a,b):
        return (np.exp(-.5j*h*a*b)*np.linalg.matrix_power(U,a)@
                np.diag(np.exp(1j*h*b*np.arange(m))))
    d=(U-np.eye(m),V-np.eye(m))
    S=sum(star(x)@x for x in d)
    return h,T,d,S


def symbols():
    count=0
    for m in (4,7,16,31,32):
        t,T,d,S=matrices(m)
        for _ in range(40):
            a,b,c,e=(int(x) for x in rng.integers(-4,5,size=4))
            near(T(a,b)@T(c,e),np.exp(.5j*t*(a*e-b*c))*T(a+c,b+e))
            count+=1
        P,Q=[(x-star(x))/(2j) for x in d]
        near(P@Q-Q@P,-.5j*sin(t/2)*sum(T(a,b) for a in (-1,1) for b in (-1,1)))
        # Squared second differences and the commutator remainder.
        near(sum(star(x@y)@(x@y) for x in d for y in d),
             S@S+sum(star(x)@(S@x-x@S) for x in d))
    print(count,"magnetic products and magnetic second-difference identities")


def curvature():
    samples=[]
    for m in (32,64,128,256):
        t,T,d,S=matrices(m)
        D=d[0]@d[1]
        E=d[1]@(d[0]+.1j*d[1])
        N=.13*star(D)@D+.24*star(E)@E
        need(np.linalg.norm(N@S-S@N)>.1*t)
        # First flux error is zero at momentum zero but need not
        # commute, and spin components can be mixed.
        A=S+N
        M=t*(d[0]+star(d[1]))*.1
        L=np.block([[A-2*t*np.eye(m), M],[star(M),A+2*t*np.eye(m)]])
        w,U=np.linalg.eigh(L)
        unit=U[:,0]
        need(abs(w[0]+t)<2*t**1.5 and w[0]<0)
        need(sqrt(sum(np.linalg.norm(S@z)**2 for z in np.split(unit,2)))<2*t)
        G=np.diag(np.r_[np.ones(m),np.zeros(m)])
        need(np.linalg.norm(L@G-G@L)>.01*t)
        samples.append((w[0]+t)/t**2)
    print("noncommuting symbols, final scaled error",float(samples[-1]))


def gaussian():
    for m in (16,32,128,512):
        t=2*pi/m
        # Work near the center of a square in symmetric gauge. Choose
        # a transverse size much larger than the magnetic length.
        R=int(9/sqrt(t))+2
        x=np.arange(-R,R+1)[:,None]
        y=x.T
        u=np.exp(-t*(x*x+y*y)/4)
        u/=np.linalg.norm(u)
        V=np.exp(-.5j*t*y)*np.roll(u,-1,axis=0)
        W=np.exp(.5j*t*x)*np.roll(u,-1,axis=1)
        revV=np.exp(.5j*t*y)*np.roll(u,1,axis=0)
        revW=np.exp(-.5j*t*x)*np.roll(u,1,axis=1)
        Su=4*u-V-W-revV-revW
        need(np.linalg.norm(Su)<1.1*t)
        need(abs(np.vdot(u,Su)-t)<t**2)
        # A constant field in this gauge cannot be used as that
        # low-energy state on a box many magnetic lengths wide.
        need(np.mean(abs(np.exp(-.5j*t*x)-1)**2)>t)
    print("four localized Gaussian tests and a constant-state foil")


if __name__=="__main__":
    symbols()
    curvature()
    gaussian()
