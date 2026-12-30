"""Timing and comparison checks for charged tubes on two transverse sections."""
from itertools import product
import numpy as np
from check_shifted_slices import need


def geometry():
    # A tube about direction j, j distinct from both axes in
    # the displayed (i,t) plane. The marked section is t=-a.
    count=0
    for L in [64,68,80,128,512,1000,2**20,6*2**24]:
        n=L//2
        for a in [2,n//8,n//4]:
            for x in (-a+1,-a//2,0,a//2,a-1):
                def reflect(p):
                    u,v=p
                    return -v,-u
                p=(x,-a)
                y=reflect(p)
                need(y==(a,-x) and reflect(y)==p)
                need(-n<sum(p)<0 and 0<sum(y)<n)
                need(max(x,a)-min(-a,x)==2*a<=n)
                count+=1
    print(count,"band placements and reflected sections")


def spin():
    # Exact sums over the n=3 shifted circle with side L=6. In
    # particular the closing shift cannot be left out of the action.
    L=6
    n=3
    bits=2**(n*L)
    def at(x,t):
        return (x-(t//n)*n)%L+(t%n)*L
    def S(x,t):
        return at(-t,-x)
    for x,t in product(range(L),range(n)):
        need(at(x,t)==at(x+n,t+n))
        if (x+t)%n==0:
            need(S(x,t)==at(x,t))
    for b in [.17,.3,.61]:
        val=np.zeros(6)
        for s in range(0,bits,4096):
            states=2*((np.arange(s,s+4096)[:,None]>>np.arange(n*L))&1)-1
            action=sum(states[:,at(x,t)]*
                       (states[:,at(x+1,t)]+states[:,at(x,t+1)])
                       for x,t in product(range(L),range(n)))
            w=np.exp(b*action)
            X=states[:,at(0,-1)]
            Y=states[:,at(0,1)]
            Z=states[:,S(0,-1)]
            right=np.array([np.ones(len(X)),(X-Y)**2,(X-Z)**2,X*Y,X*Z,
                            X*states[:,at(1,-1)]])
            val+=right@w
        val/=val[0]
        need(val[2]<=2*val[1]+1.e-12)
        need(val[3]**2<=val[4]+1.e-12)
        print("exact spin comparison",b,"time",val[1],"reflected",val[2])
    # An ordinary square's far parallel diagonal is only setwise
    # invariant, even for this smallest test.
    need((0,n)!=((-n)%L,0))


def gaps():
    # Check the norm loss under a spectral split without bounding
    # the number of almost-degenerate states by one.
    for L in [4,5,16,63,246,10000]:
        lam=np.linspace(0,1,121)
        for s in [1,L//2,L-1]:
            u,v=lam[None,:],lam[:,None]
            a=(u**s-v**s)*(u**(L-s)-v**(L-s))
            b=(u-v)*(u**(L-1)-v**(L-1))
            need(np.min(a)>-1.e-12 and np.max(a-s*b)<1.e-12)
    # Each torus of bounded odd part can be coarsened on a single
    # integer grid. If the odd part grows there need be no such grid
    # of uniformly bounded top circumference.
    for m in (1,3,5,7,99):
        for k in (15,35,70):
            L=m*2**k
            N=m*2**12
            need(L%N==0 and ((L//N)&(L//N-1))==0)
    for j in (1,10,100,1000):
        L=(2*j+1)*2**j
        need(L//(L&(-L))==2*j+1)
    print("spectral comparison and unbounded odd part caveat")


if __name__=="__main__":
    geometry()
    spin()
    gaps()
