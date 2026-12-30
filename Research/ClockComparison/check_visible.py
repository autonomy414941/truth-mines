"""Direct checks for the outgoing support obstruction in visible.tex."""
from math import pi
import numpy as np
from numpy.polynomial.legendre import leggauss
import sympy as s


def algebra():
    # Exact outward spherical mean for all offsets a<R.
    a,b=s.symbols("a b",positive=True)
    mean=((b+a)**3-(b-a)**3)/(6*b*a)
    assert s.expand(mean-b-a*a/(3*b))==0
    # Eikonal graph in variable lapse and spatial scale, zero shift.
    # g=-N^2 dt^2+A^2 dr^2+B^2 dOmega^2. F'(r)=A/N.
    A,N,B,r,t=s.symbols("A N B r t",positive=True)
    Bt,Br=s.symbols("Bt Br",real=True)
    W=N*A*B**2
    Fp=A/N
    J=s.simplify(W*Fp/A**2)
    P=s.simplify(W/N**2)
    theta=2*(Bt+(N/A)*Br)/B
    assert s.simplify(s.diff(J,B)*(Br+Fp*Bt)-P*theta)==0
    # F=min(front1,front2). The singular term has the negative sign.
    x,d,e=s.symbols("x d e",positive=True)
    z=s.symbols("z",real=True)
    F1,F2=s.sqrt((z-d)**2+x*x),s.sqrt((z+d)**2+x*x)
    jump=s.simplify((s.diff(F1,z)-s.diff(F2,z)).subs(z,0))
    assert s.simplify(jump+2*d/s.sqrt(d*d+x*x))==0
    # In the clipped current the sign follows even with a worst-case vector error.
    assert s.simplify((3*e)**2-3*e*e-6*e*e)==0
    print("spherical mean, variable lapse current and crease sign verified")


def near_flat():
    gen=np.random.default_rng(2026123001)
    for j in range(30000):
        e=10**gen.uniform(-8,-2)
        U,_=np.linalg.qr(gen.normal(size=(4,4)))
        g=np.diag([-1.,1.,1.,1.])+U@np.diag(gen.uniform(-e,e,size=4))@U.T
        W=np.sqrt(-np.linalg.det(g))
        I=np.linalg.inv(g)
        a=gen.normal(size=3)
        a/=np.linalg.norm(a)
        c=I[0,0]
        B=I[0,1:]@a
        A=a@I[1:,1:]@a
        p=a*(B+np.sqrt(B**2-c*A))/A
        J=W*(-I[1:,0]+I[1:,1:]@p)
        assert abs(np.r_[1,-p]@I@np.r_[1,-p])<2.e-14
        assert np.linalg.norm(J-p)<=8*e
        assert abs(np.linalg.norm(p)-1)<=8*e
        # Test at grazing as well as at a generic angle.
        n=a if j%2 else U[1:,0]/np.linalg.norm(U[1:,0])
        plane=(1-40*e)*n
        assert (J-plane)@(p-plane)>0
    print("30000 perturbed Lorentz matrices including aligned gradients")


def tilted():
    gen=np.random.default_rng(96)
    u,w=leggauss(80)
    az=(np.arange(84)+.5)*(2*pi/84)
    m=np.sqrt(1-u*u)[:,None]
    sphere=np.stack([m*np.cos(az),m*np.sin(az),u[:,None]*np.ones_like(az)],axis=-1)
    directions=sphere.reshape((-1,3))
    weights=np.repeat(w/2/len(az),len(az))
    assert np.sum(weights[np.linalg.norm(directions[:,:2],axis=1)>=.75])>.5
    n=np.array([0.,0.,1.])
    for j in range(96):
        X=gen.normal(size=(16,3))
        X/=np.linalg.norm(X,axis=1)[:,None]
        X*=gen.uniform(.02,1,size=(16,1))
        t=gen.uniform(-1,1,size=16)
        i=np.argmax(X@n-t)
        D=X[i]@n-t[i]
        if D<=0:
            t[i]=X[i]@n-.01
            D=.01
        delta=D*gen.random()
        center=X[i]+8*n
        end=center+4*directions
        F=np.min(t+np.linalg.norm(end[:,None,:]-X[None,:,:],axis=2),axis=1)
        G=np.minimum(F,end@n-delta)
        # A compact discrete K need not be trapped. The positive mean deficit
        # is precisely what contradicts the distributional inequality.
        lower=0.5*min(1/28,D-delta)
        assert weights@G-(center@n-D)>=lower-5.e-12
    print("96 arbitrary finite source supports and clipped mean obstruction")


def cusp():
    for k in range(5,22):
        r=2.**(-k)
        u=np.linspace(0,1,129)
        f=-r*u+(r*u)**2
        assert np.max(abs(f/r+u))==r
        assert np.all(f[1:]>-r*u[1:])
    print("strict graph example with vanishing relative separation")


if __name__=="__main__":
    algebra()
    near_flat()
    tilted()
    cusp()
