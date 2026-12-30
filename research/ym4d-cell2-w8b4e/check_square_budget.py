"""Deterministic tests for dyadic square budgets and mixed-scale pullbacks.

The scalar recurrence uses a sample small prefactor, not a proposed Wilson
constant. The stencils here are the flat scalar majorants, with *all* their
positive entries retained. Coarse-grid origins need not agree.
"""
import math
from collections import defaultdict
import numpy as np


def require(b,*msg):
    if not b:
        raise ArithmeticError(msg)


def kernels():
    eta=.08
    for m in [1,2,3,4,7,13,32,63,64,65,128,255,512,2048,8192,32768]:
        h=m.bit_length()   # ceil(log2(m+1))
        idx=np.arange(h+1)
        omega=m**(-.5)+2.**(-idx)
        force=omega[np.minimum(h,np.arange(m))]
        weight=omega[:h]
        require(weight.sum()<=4,weight)
        require(np.linalg.norm(force)<=4,(m,force))
        # Exact forward scalar solve, index = distance from top minus 1.
        s=np.zeros(m)
        for i in range(m):
            ell=min(i,h)
            s[i]=eta*(force[i]+weight[:ell]@s[i-ell:i][::-1])
        require(np.linalg.norm(s)<=eta*np.linalg.norm(force)/(1-eta*weight.sum())+1e-13)
        if m in [3,32,128,2048,32768]:
            print("m,h,forcing l2,kernel l1,solution l2,linear l1",
                  m,h,*(round(float(x),7) for x in
                        (np.linalg.norm(force),weight.sum(),np.linalg.norm(s),s.sum())))
    # The same convolution expanded all the way to the source need not close.
    full=m**(-.5)+2.**(-np.arange(m))
    require(eta*full.sum()>10 and eta*weight.sum()<.32)
    require(s.sum()>14 and np.linalg.norm(s)<.32)
    # A constant sup estimate at every level sees occasional O(eta) spikes.
    require(m*eta**2>200)
    # One order less averaging is insufficient at the borderline.
    weak=m**(-.25)+2.**(-np.minimum(h,np.arange(m)))
    require(np.linalg.norm(weak)>13)


offsets=[(-1,0),(0,0),(1,0),(2,0),(0,-1),(0,1),(1,-1),(1,1)]


def descend(a):
    out=defaultdict(int)
    for (x,y),v in a.items():
        for u,w in offsets:
            out[2*x+u,2*y+w]+=v
    return out


def stencil():
    # Work with integers, a is 4^r times the true pullback of a unit mass.
    a={(0,0):1}
    layers=[]
    for r in range(9):
        s=1<<r
        require(sum(a.values())==s**3)
        require(max(a.values())<=s)
        require(all(max(abs(x),abs(y))<=2*s for x,y in a))
        require(sum(v*v for v in a.values())<=s**4)
        if r<=4:
            # Exact dissipation before/after one descent.
            b=descend(a)
            k2=sum(v*v for v in a.values())
            grad=sum(2*(k2-sum(a.get((x+i,y+j),0)*v for (x,y),v in a.items()))
                     for i,j in ((1,0),(0,1)))
            require(16*k2-sum(v*v for v in b.values())==2*grad)
        layers.append(a)
        if r<8:
            a=descend(a)
    rng=np.random.default_rng(431)
    tests=0
    for i in range(9):
        for j in range(i+1):
            a,c=layers[i],layers[j]
            t=1<<i
            for x0,y0 in [(0,0),(1,-1),(-3,5),*rng.integers(-t,t+1,size=(4,2)).tolist()]:
                q=sum(v*a.get((x+x0,y+y0),0) for (x,y),v in c.items())
                require(q<=2**(j-i)*4**(i+j),i,j,x0,y0)
                tests+=1
    print("exact flat majorants through level 8 and",tests,"displaced overlaps")


def sums():
    # Cross-scale Cauchy bound versus coherent contributions if decay is lost.
    for m in [1,7,43,512,4096]:
        rho=.74
        d=np.arange(1,m)
        val=m+2*np.sum((m-d)*rho**d)
        require(val<=(1+rho)/(1-rho)*m)
    require(m*m/val>500)
    # Explicit local Cauchy factors for spatial averaging including nonpowers.
    for L in [80,94,128,131,7546,65534,10000019]:
        g=sum(math.sqrt((1<<k)/L) for k in range(L.bit_length()))
        require(g<1/(1-2**(-.5)))
    print("geometric cross-scale and translated averages")


if __name__=="__main__":
    kernels()
    stencil()
    sums()
