"""Tests of the projection family, spatial Jacobian and averaging in verticalpair.tex."""
from fractions import Fraction as F
from random import Random
from math import sqrt
import numpy as np


def contact():
    # Flows with a large level derivative. The contact derivative depends only
    # on the moving endpoint, even when the change of frame has a huge slope.
    import sympy as s
    u,p,x,y,v,r,t=s.symbols('u p x y v r t', real=True)
    lam=s.symbols('l', positive=True)
    f = lam*s.sin(v/lam**3)
    a = s.exp(u*f)
    c = s.Matrix([u*s.sin(t+u)+u*f,u*u*f**2])
    def phi(q,w,X):
        return (a.subs(u,q)/a.subs(u,w)*(X-c.subs(u,w))+c.subs(u,q))
    X=s.Matrix([x,y])
    start=phi(r,p,X)
    path=phi(u,r,start)
    diff=path.diff(v).subs(u,p)
    assert diff.applyfunc(s.simplify)==s.zeros(2,1)
    b=f*(X-c)+c.diff(u)
    assert (path.diff(u).subs(u,p)-b.subs(u,p)).applyfunc(s.simplify)==s.zeros(2,1)
    print("Contact with a ray cancels the derivative of both angular transports")


def determinant():
    # Null tangent and two orthogonal angular vectors in a shifted target frame.
    rng=Random(155)
    def draw():
        return F(rng.randint(-8,8),rng.randint(1,7))
    def scalar(x,y):
        return sum(t*s for t,s in zip(x,y))
    for _ in range(48):
        u,v=draw(),draw()
        n=[(1-u*u-v*v)/(1+u*u+v*v),2*u/(1+u*u+v*v),2*v/(1+u*u+v*v)]
        e1=[-2*u/(1+u*u+v*v),1-2*u*u/(1+u*u+v*v),-2*u*v/(1+u*u+v*v)]
        e2=[-2*v/(1+u*u+v*v),-2*u*v/(1+u*u+v*v),1-2*v*v/(1+u*u+v*v)]
        shift=[draw()/30 for i in range(3)]
        lapse=1+abs(draw())
        nz=[lapse*k-t for k,t in zip(n,shift)]
        assert scalar(n,e1)==scalar(n,e2)==scalar(e1,e2)==0
        assert scalar(n,n)==scalar(e1,e1)==scalar(e2,e2)==1
        area_vec=[e1[(i+1)%3]*e2[(i+2)%3]-e1[(i+2)%3]*e2[(i+1)%3]
                  for i in range(3)]
        assert scalar(area_vec,nz)==lapse-scalar(n,shift)>F(1,2)
    print("48 exact spatial Jacobians on null cuts with target time shift")


def bridge():
    # Strongly concentrated high-cost obstacles along synchronized traversals.
    # Test the two random parameters against the disk maximal bound on a
    # continuous model with an explicit L1 bound in longitudinal position.
    rng=np.random.default_rng(423)
    eps=.12
    n=2000
    tau=np.arange(1024)/1024+.5/1024
    for power in [4,8,12]:
        width=2.**(-power)
        # x1 = lambda * (1 + random offset).
        # Obstacle tracks lambda at a fixed start time with transverse profile.
        w=rng.uniform(-1,1,n)
        s=rng.uniform(0,eps,n)
        height=1./sqrt(width)
        x1=tau[None,:]*(1+eps*w[:,None])
        z=s[:,None]+(1-eps)*tau[None,:]
        delta=z-(eps/2+(1-eps)*x1)
        cost=height*np.mean(abs(delta)<width)
        bound=2*sqrt(width)/eps
        assert cost < bound
        assert height > bound/2
        print("Moving barrier of height",height,"averaged moving cost",round(cost,6),
              "upper bound",round(bound,6))
    # Check one-sided incoming bound including shear rotating relative to tilt.
    for _ in range(1500):
        k=rng.normal(size=(2,2))
        k=k+k.T
        a=rng.normal()
        p=rng.normal(size=2)
        h=np.exp(rng.uniform(-15,15))
        q=(p@p+1/h**2)/2
        rhs=max(0,a-2*min(0,np.linalg.eigvalsh(k)[0]))
        assert a-p@k@p/q <= rhs+1.e-10
    print("Signed log-speed cost valid on 1500 rotated screens")


if __name__=="__main__":
    contact()
    determinant()
    bridge()
