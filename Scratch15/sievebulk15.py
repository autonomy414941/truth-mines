"""Finite log-Gaussian tests. Build the helper with
g++ -O3 -fPIC -shared sievebulk15.cpp -o sievebulk15.so
No zero-free-region inference from these floating point checks."""
import numpy as np
from scipy.special import rgamma
from scipy.integrate import trapezoid
from scipy.interpolate import CubicSpline
import ctypes,sys
from math import log,exp,pi,sqrt
from wedge15 import coeffs
def coef(N,D):
    c=np.zeros(N+1)
    func=ctypes.CDLL('./sievebulk15.so').coefficients
    func.restype=None;func.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
    func(N,D,c.ctypes.data)
    a=coeffs(D)
    for n in range(1,1025):
        if any(n%p==0 for p in [2,3,5,7,17]):continue
        assert abs(sum(a[n//j]*c[j]*j for j in range(1,n+1) if n%j==0)-int(n==1))<1e-7
    return c
def kernel(xs,T,L,D,scale=1):
    t=np.arange(1200*scale+1)*34/(T*1200*scale)
    s=1j*t
    h=2*pi/sqrt(9248 if D==17 else 18496)
    g=np.exp(log(h)*s)*rgamma(1+s)
    for p in (3,5,7):
        x=np.exp(-log(p)*s)
        g*=1+x*(x-coeffs(D)[p])/p
    A=s*g*2*np.cos(t*L)*np.exp(-(T*t/2)**2)
    return trapezoid(np.real(np.exp(-np.outer(xs,s))*A),t,axis=1)/pi
def probe(N,D):
    coef0=coef(N,D); k=np.where(coef0!=0)[0]; x=np.log(k)
    w=coef0[k];del coef0
    xs=np.linspace(0,log(N),2600)
    A={17:1/.20853541772566728,1156:1/.15661334406277236}[D]
    for T in (2.7,3.15,3.5,3.9,4.15):
        L=T**(4/3)
        WW=kernel(xs,T,L,D)
        assert max(abs(WW[::400]-kernel(xs[::400],T,L,D,2)))<1.e-12
        W=CubicSpline(xs,WW)
        approx=np.cumsum(w*W(x))
        z=min(np.searchsorted(x,T**2,side='right'),len(approx))-1
        print('D',D,'T',T,'scaled trace small/large cutoff',round(A*approx[z],9),round(A*approx[-1],9),'max log',round(x[-1],4),flush=True)
if __name__=='__main__':
    for D in (17,1156):probe(int(sys.argv[1]) if len(sys.argv)>1 else 40000000,D)
