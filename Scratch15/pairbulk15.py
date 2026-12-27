"""Finite diagnostics on four frequencies of the same signed sum.
The parameters are intentionally moderate (not the asymptotic range).
The Gaussian prime shortcut must agree with actual root counts."""
import numpy as np
from math import log,pi
from inertpair15 import levels,factor,primerange,point_group
import ctypes,sys
def test(N,D):
    a=1 if D==17 else 2
    B=np.zeros((4,N+1),dtype=np.float64)
    fx=ctypes.CDLL('./pairbulk15.so').paircoeff
    fx.restype=None
    fx.argtypes=[ctypes.c_int,ctypes.c_int]+[ctypes.c_void_p]*4
    fx(N,D,*[v.ctypes.data for v in B])
    prod=pi/4*0.5
    # Independent local checks, including at bad primes.
    for p in primerange(3,280):
        chi=1 if p%4==1 else -1
        j=5 if p<12 else 2
        h=17*(2 if D==17 else 4) if p==17 else len(point_group(D,p))
        V=[[h*p**k for k in range(j)]]
        for l in ([a,-1,0],[1,0,0],[a,1,0]):
            V.append([0]*j if p==17 else levels(factor(D,l,p)[2],p,j))
        for l,v in enumerate(V):
            for k,(c,t) in enumerate(zip([1]+v,v),1):
                assert abs(B[l,p**k]-chi**k*(t-c)/p**k)<1.e-13,(D,l,p,k,v,B[l,p**k])
    for p in primerange(3,200000):
        q=1/p
        prod*=(1-q)**3 if p==17 else (1+2*q)*(1-q)**2 if p%4==1 else (1-q*q)
    expected=np.array([4*.20853541772566728 if D==17 else 8*.15661334406277236,prod,prod/2,0.])
    print("D",D,"expected (rounded)",expected)
    for T,L in [(2,7),(2.6,8),(3,8),(3.5,7.5),(4,7),(5,5),(6,4),(7,3)]:
        val=np.zeros(4)
        for i in range(1,N+1,1000000):
            r=np.arange(i,min(i+1000000,N+1),2)
            val+=B[:,i:i+1000000:2]@np.exp(-((np.log(r)-L)/T)**2)
        print(T,L,np.round(val/(T*np.sqrt(pi)),7))
if __name__=="__main__":
    for D in (17,1156):test(int(sys.argv[1]),D)
