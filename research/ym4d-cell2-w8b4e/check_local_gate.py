"""Tests for a polynomial sharpness family in a single mesoscopic window."""
from math import comb
import mpmath as mp
import numpy as np
from scipy.special import betainc
from check_prefactor_cap import need,near


def H(z,n):
    v=1-z*z
    s=mp.mpc(0)
    for i in range(n,-1,-1):
        s=s*v+mp.mpf(comb(2*i,i))/4**i
    return (1+z*s)/2


def finite_roots():
    # Remove the forced (1+s)^(N+1) and parameterize by v=1-s.
    # The double precision polynomial roots are only starting guesses.
    # Count the points actually refined inside the annulus.
    mp.mp.dps=80
    for N in (8,16,24,32,64,96,120):
        a=[mp.mpf(comb(N+j,j))/2**j for j in range(N+1)]
        x=np.roots(np.array([float(v) for v in a[::-1]]))
        P=lambda s:mp.polyval(a[::-1],1-s)*((1+s)/2)**(N+1)
        for t in [mp.mpc(.4,.3),mp.mpc(-.2,.1),mp.mpc(1.1,.6),mp.mpc(-.5,0)]:
            need(abs(H(t,N)-P(t))<mp.mpf('1e-46'))
        found=[]
        for v in x:
            if abs(1-v)>.52:
                continue
            t=mp.mpc(1-v)
            z=mp.findroot(P,(t,t+mp.mpc(1.e-9,1.e-9)),
                          tol=mp.mpf('1e-56'),maxsteps=20)
            need(abs(H(z,N))<mp.mpf('1e-49'))
            if mp.mpf(1)/32<abs(z)<mp.mpf(1)/2:
                w=mp.sqrt(1/(8*z))
                need(.5<abs(w)<2 and w.real>0)
                if all(abs(z-a)>1.e-15 for a in found):
                    found.append(z)
        print("N, roots refined in chart",N,len(found))
        need(len(found)<=N)
    need(len(found)>=6)


def branches():
    # The side next to the imaginary axis must be suppressed while
    # the real side must be close to one.
    for n in [8,128,1024,10000,100000]:
        x=np.linspace(1/32,.5,501)
        left=betainc(n+1,n+1,(1-x)/2)
        right=betainc(n+1,n+1,(1+x)/2)
        need(np.max(abs(1-left-right))<1.e-12)
        need(np.max(left)<=3*np.sqrt(n)*np.exp(-n/1024))
        print("N, largest real error",n,max(left))
    # The vertical segment from a near-edge point has its base on
    # the negative real axis and lives inside |1-s^2|<1.
    y=np.linspace(.5,2,350)
    for t in np.linspace(np.pi/2-.08,np.pi/2,35):
        s=np.exp(-2j*t)/(8*y*y)
        need(max(s.real)<-.03)
        for a in [0.,.35,.79,1.]:
            need(max(abs(1-(s.real+1j*s.imag*a)**2))<1-1.e-4)
    print("near-edge rays and vertical continuation tested")


if __name__=="__main__":
    finite_roots()
    branches()
