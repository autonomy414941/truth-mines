"""Finite-volume radial cochain and energy--entropy exponent tests."""
from math import pi,log,exp,sqrt
import numpy as np


def require(ok,*w):
    if not ok:
        raise ArithmeticError(w)


def radial(w):
    # Flux out of (i,j)'s cell across the edge at x=i+1/2.
    # x>0, y>=0; use the two reflection symmetries below.
    k=np.arange(int(w)+3,dtype=float)
    x=k[:,None]+.5
    y=k[None,:]
    high=np.sqrt(np.maximum(w**2-x*x,0.))
    b=np.minimum(y+.5,high)
    a=np.maximum(y-.5,-high)
    v=(np.arctan(b/x)-np.arctan(a/x)-x*(b-a)/w**2)/(2*pi)
    v[b<=a]=0
    # Recover the removed continuous unit charge from cell divergence.
    u=v.copy()
    u[1:]-=v[:-1]
    u[0]*=2
    density=-u-u.T
    density[0,0]+=1.
    weights=np.ones_like(k)*2
    weights[0]=1.
    require(density.min()>-1.e-14)
    require(density.max()<1/(pi*w*w)+1.e-14)
    require(abs(weights@density@weights-1.)<2.e-12)
    require(weights@(density**2)@weights<=1/(pi*w*w)+1.e-14)
    require(np.max(abs(v))<=.25)
    # Both axes and both signs of x. The y symmetry is in weights.
    energy=4*sum(((pi*v)**2)@weights)
    orbit=4*sum((4*np.sin(.5*pi*v)**2)@weights)
    require(orbit<=energy<=orbit+1.)
    require(abs(energy-(pi/2)*log(w))<2.)
    return energy,orbit


def scan():
    A=[]
    for w in (1.,1.5,2,3.12,4,5,8,16,32,64,128,256,512,1024):
        h,d=radial(w)
        if w>=8:
            A.append((h,d))
    for i in (0,1):
        rate=(A[-1][i]-A[-2][i])/log(2)
        require(abs(rate-pi/2)<1.e-4)
        print("radial",("angle","chord")[i],"last slope",rate)
    # Doubling the radial charge would use four times the angular
    # energy. A center reversal in SU(2) needs pi, not 2*pi.
    require(abs(np.exp(1j*pi)+1)<1.e-14 and abs(np.exp(2j*pi)-1)<1.e-14)
    require(abs(np.exp(2j*pi)+1)>1.9)


def bookkeeping():
    # Work in logarithms to test asymptotic regimes in either order.
    for t in (300.,1000.,10000.,1.e6,1.e9,1.e12):
        for u in (.2,.4,.8,1.):
            R=(u/2)*t-5*log(t)
            if R<4*log(t):
                continue
            # Mark exponent b/(R^2 log^2 R) in log units relative to b/t_min.
            rate=t-2*R-2*log(R)
            require(rate>=8*log(t))
            # Projection/animal entropy and the free-energy correction.
            require(rate-2*log(t)>=6*log(t))
            q=pi*u/4
            require(abs(q-(pi/2)*u/2)<1.e-11)
            require((pi/2)*(R-3*log(t))/t<q)
            # A constant deficit from the exponents fails at the endpoint.
            if t>1.e9:
                require((pi/2)*(R-3*log(t))/t>q-.00001)
    # Replacing the logarithmic charge by a linear one can mask the lower
    # exponent even though both grow with the core radius.
    require(1024/log(1024)>140)
    print("two-parameter exponent checks passed")


if __name__=="__main__":
    scan()
    bookkeeping()
