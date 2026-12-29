"""Tests for areas.tex. Requires Python 3, NumPy, SciPy and SymPy.

The inverse HJ example is evaluated by characteristics, with its Hessian
computed by differentiating the characteristic map. No finite differences
are used for the wave operator. Test thresholds concern this sample only.
"""
import numpy as np
import sympy as s
from scipy.optimize import brentq


def radial():
    r,b=s.symbols("r b",positive=True)
    # Smooth enough compact radial polynomial. The region meets r in [b,1].
    p=(1-r**2)**4
    left=s.integrate(2*(r-b)*s.diff(r**2*s.diff(p,r),r),(r,b,1))
    right=2*b*b*p.subs(r,b)+4*s.integrate(r*p,(r,b,1))
    assert s.expand(left-right)==0
    # Gram determinant of the two gradients in the radial-time plane.
    X=s.Matrix([[1,1],[1,-1]])
    assert (X*s.diag(-1,1)*X.T).det()==-4
    print("radial identity, area coefficient, both wave signs: exact")


def hj(v,x,y,q,sign,P):
    Z=np.array([v,*y])
    M=np.diag([2*q,1.,1.])
    z=Z.copy()
    for _ in range(30):
        w=z[0]
        Y=z[1:]
        a=(P-1)*w**(-P)
        ap=-P*a/w
        app=P*(P+1)*a/w**2
        d=-5+q+Y@Y/2
        p=np.array([a+sign*ap*d,*(sign*a*Y)])
        mp=M@p
        rho=np.sqrt(1-p@mp)
        nextz=Z-x*mp/rho
        if np.linalg.norm(nextz-z)<1e-14:
            break
        z=nextz
    assert np.linalg.norm(z-nextz)<1e-11
    G=-w**(1-P)+sign*a*d
    F=G+x/rho
    Ft=p[0]
    D2=np.zeros((3,3))
    D2[0,0]=ap+sign*app*d
    D2[0,1:]=D2[1:,0]=sign*ap*Y
    D2[1:,1:]=np.eye(2)*sign*a
    D2H=M/rho+np.outer(mp,mp)/rho**3
    Hzz=D2@np.linalg.inv(np.eye(3)+x*D2H@D2)
    Hxx=mp@Hzz@mp/rho**2
    assert np.linalg.norm(Hzz-Hzz.T)<1e-11
    minuswave=(Hxx+np.trace(M@Hzz))/Ft
    # F_q at fixed graph label: characteristic integral of -p_v^2/rho.
    Fq=sign*a-x*p[0]**2/rho
    E=np.array([rho,*p[1:]])
    assert abs(E@E+2*q*Ft**2-1)<1e-14
    return F,Ft,minuswave,Fq,E


def run():
    rng=np.random.default_rng(682903)
    n=0
    for P in [1.08,1.25,1.5,1.96,2.,2.5,3.2]:
        for q in [0.,.03,.15,.25]:
            for _ in range(16):
                v0=float(10**rng.uniform(2.4,3.5))
                x=rng.uniform(-.3,.3)
                angle=rng.uniform(-np.pi,np.pi)
                y=rng.uniform(1.2,1.8)*np.array([np.cos(angle),np.sin(angle)])
                t=x-v0**(1-P)
                obs=[]
                for sig in [1,-1]:
                    v=brentq(lambda w:hj(w,x,y,q,sig,P)[0]-t,v0-7,v0+7,xtol=1e-8)
                    F,Ft,W,Fq,E=hj(v,x,y,q,sig,P)
                    assert abs(t-F)<1e-10
                    assert .75<Ft/((P-1)*v**-P)<1.25
                    assert 1.5<sig*W<2.5
                    assert .8<sig*Fq/Ft<1.2
                    obs.append((v,Ft,E))
                (U,A,N),(V,B,L)=obs
                assert 4<U-V<11
                if q==0:
                    pairing=np.sum((N-L)**2)/(2*A*B)
                    assert 2<pairing<8
                n+=1
    print(n,"mass/exponent/position triples checked by inverse characteristics")


if __name__=="__main__":
    radial()
    run()
