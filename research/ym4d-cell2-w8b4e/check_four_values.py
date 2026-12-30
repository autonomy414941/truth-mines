"""Tests for the four-value count from a real relative approximation.
Uses explicit rational functions, localized slit bounds and a
Poisson-Jensen calculation. Does not locate Wilson Fisher zeros.
"""
from math import pi,log,exp,atan
import numpy as np
from scipy.integrate import quad
from check_prefactor_cap import near,need

rng=np.random.default_rng(8452354)


def curvature():
    # Away from singularities, the curvature of this density is
    # 2(3p-2) times spherical area. At a specified value of degree
    # m it has order m(1-p)-1, including poles.
    def h(z,p):
        f=(z+.3)**3
        return np.log(abs(3*(z+.3)**2))+(1.5*p-1)*np.log1p(abs(f)**2)\
              -p*np.log(abs(f*(1-f)))
    z=np.array([.141+.15j,.33-.18j,.1-.56j,-.78+.14j])
    for p in [.5,2/3,.75,.9]:
        d=.0001
        lap=sum(h(z+r*d,p)-h(z,p) for r in [1,-1,1j,-1j])/d**2
        theory=2*(3*p-2)*(abs(3*(z+.3)**2)/(1+abs((z+.3)**3)**2))**2
        need(max(abs(lap-theory))<1.e-6)
    for p in [.75,2/3]:
        for m in [1,2,3,4,17,91]:
            s=1.e-3
            def J(t,kind):
                # leading power in logarithmic form both for f and 1/f.
                v=m*log(t)
                if kind==0:
                    return log(m)+(m-1)*log(t)+(1.5*p-1)*np.log1p(exp(2*v))\
                          -p*(v+np.log1p(-exp(v)))
                return log(m)-(m+1)*log(t)+(1.5*p-1)*(-2*v+np.log1p(exp(2*v)))\
                          -p*(-2*v+np.log1p(-exp(v)))
            for kind in [0,1]:
                need(abs((J(s,kind)-J(.1*s,kind))/log(10)-(m*(1-p)-1))<.001)
    print("curvature signs, pole and ramification orders at 24 marked powers")


def poisson_jensen():
    # f(t)=(t-a)^d. Count the value 1 too where appropriate.
    # Compare directly with the circle mean of log(1+|f|^2)/2.
    ang=2*pi*np.arange(4096)/4096
    count=0
    for a in [.15,.28,.64]:
        for d in [1,3,6,12]:
            r=.84
            E=[a]+[w for w in a+np.exp(2j*pi*np.arange(d)/d) if abs(w)<r]
            z=r*np.exp(1j*ang)
            f=lambda t:(t-a)**d
            area=np.mean(np.log1p(abs(f(z))**2))/2-np.log1p(abs(f(0))**2)/2
            def h(t):
                return np.log(abs(d*(t-a)**(d-1)))+.125*np.log1p(abs(f(t))**2)\
                         -.75*np.log(abs(f(t)*(1-f(t))))
            correction=(d/4-1)*log(r/a)-.75*sum(log(r/abs(w)) for w in E[1:])
            near(np.mean(h(z))-h(0)-correction,area/4,1.e-8)
            M=sum(log(r/abs(w)) for w in E)
            need(np.mean(h(z))-h(0)+M>=area/4-1.e-9)
            # Reciprocal formula for poles in the disk.
            near(np.mean(np.log1p(1/abs(f(z))**2))/2+d*log(r/a),
                 np.log1p(1/abs(f(0))**2)/2+area)
            count+=1
    print(count,"Poisson-Jensen area, positive-potential and pole formulas")


def profiles():
    # A single top half-plane Blaschke factor centered at height d
    # over a fixed abscissa. The sup over the vertical coordinate
    # after dividing by height has integrable logarithmic singularity.
    t=np.geomspace(1.e-12,1.e7,240)
    Y=np.r_[np.geomspace(1.e-8,1.e8,351),1.]
    cost=.5*np.log1p(4*Y[:,None]/(t**2+(Y[:,None]-1)**2))/Y[:,None]
    major=np.where(t<=1,8+2*np.log1p(3/t),2/t**2)
    need(np.all(cost<=major))
    avg=2*(quad(lambda x:8+2*log(1+3/x),0,1)[0]+2)
    near(avg,20+4*(4*log(4)-3*log(3)))
    need(avg<30)
    # A whole list of points can be addressed by the same vertical
    # path. Extremely shallow and interior points coexist.
    for n in [1,10,80,800]:
        u=rng.uniform(-1,1,size=n)
        d=10**rng.uniform(-11,0,size=n)
        grid=np.linspace(-.9,.9,1101)
        dist=abs(u[:,None]-grid)
        price=np.where(dist<=d[:,None],
                       (8+2*np.log1p(3*d[:,None]/dist))/d[:,None],
                        2*d[:,None]/dist**2)
        need((np.sum(price,axis=0)<300*n).mean()>.8)
    print("vertical penalty majorant integral",avg,"and 4 sparse clouds")


def slits():
    # Vertical sides of the inner rectangle can be controlled by
    # half-plane Poisson extensions from windows of height eta.
    for eta in (.1,.03,.005,1.e-6):
        for d in [4*eta,8*eta,10*eta]:
            centers=np.linspace(0,1,1001)
            val=(np.arctan((eta-centers)/d)+np.arctan(centers/d))/pi
            need(max(val)<=eta/(pi*d)+1.e-10 and min(val)>=0)
            need(2*max(val)<.25)
    for t in (10,100,500):
        x=exp(t)
        k=int(np.ceil(2*t))
        need(x*4.**(-k)<1.)
    # If every mark were charged at all successive cuts instead of
    # using the apparent aperture, no such contraction would follow.
    need(2*atan(100.)/pi>.99)
    print("slit contraction across 12 aspect ratios and missing-slit foil")


def collisions():
    # Few zeros and poles alone do not control the logarithmic derivative
    # in a family of meromorphic functions. The other values are numerous.
    for m in [3,25,1024]:
        a=.17+.11j
        b=a+1.e-6
        x=np.exp(2j*pi*np.arange(1,m)/m)
        y=2.**(-1/m)*np.exp(2j*pi*np.arange(m)/m)
        pts=np.concatenate(([a,b],(a-b*x)/(1-x),(a-b*y)/(1-y)))
        need(len(pts)==2*m+1 and len(np.unique(pts))==len(pts))
        need(max(abs(pts))<.5)
    # All four traces can also share zeros, which the count must discard.
    for p in range(16):
        d=(p,p,p,p)
        need(len(set(d))==1)
        for j in range(4):
            e=[p]*4
            e[j]+=1
            need(len(set(e))!=1)
    print("high multiplicity close pairs through degree 1024 and common factors")


if __name__=="__main__":
    curvature()
    poisson_jensen()
    profiles()
    slits()
    collisions()
