"""Exact and numerical tests of flatcuts.tex, Python 3 with SciPy, NumPy, SymPy.

For k large the angular layer is very narrow. We integrate in a stretched
coordinate on that layer and separately on each smooth complement.
Both the raw optical product and its independent integrated form are used.
"""
import math
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq


def density(z,r,k,a=2.,b=1.):
    t=math.tanh(k*z)
    s2=1-z*z
    s=math.sqrt(max(s2,0))
    y=a+b*t
    # Stable sech squared.
    w=math.exp(-2*abs(k*z))
    sech2=4*w/(1+w)**2
    y1=b*k*sech2
    y2=-2*y1*k*t
    A=s2*y
    Az=s2*y1-2*z*y
    Azz=s2*y2-4*z*y1-2*y
    D=math.hypot(r,A)
    Dz=A*Az/D
    Dzz=A*Azz/D+r*r*Az*Az/D**3
    l=D+A
    m=r*r/l
    J=2*D/(r*r)
    # d_theta=(D-A)_theta-2*cot(theta)*A, w_theta=sin(theta)*g
    C=Az-Dz-2*z*y
    Cz=Azz-Dzz-2*y-2*z*y1
    g=C/l
    gz=(Cz-g*(Dz+Az))/l
    v2=s2*g*g
    dW=(z*g-s2*gz)/l+z*g/m
    out=(1-v2)*J-2*dW+2*v2/l
    outNorm=D/r*out
    raw=r*r*J*out/4
    ibp=(D*D/(r*r))*(1+v2)-s2*Dz*g/l
    shear=(A/D)**2
    # Raw vacuum flux, including the torsion.
    zeta2=s2*(Dz/D-g)**2/l**2
    fluxDensity=(r*outNorm*shear+2*r*r*zeta2)/4
    return raw,ibp,outNorm,shear,fluxDensity


def integrate(r,k,idx):
    cut=min(1.,32./k)
    f=lambda z:density(z,r,k)[idx]
    z=quad(lambda x:f(x/k)/k,-k*cut,k*cut,epsabs=1e-9,epsrel=1e-10,limit=240)[0]
    if cut<1:
        z+=sum(quad(f,i,j,epsabs=1e-9,epsrel=1e-10,limit=240)[0]
               for i,j in [(-1.,-cut),(cut,1.)])
    return z/2


def compactness(r,k):
    return 1-integrate(r,k,1)


def run():
    for k in [1e3,1e4,1e5,1e6]:
        r=1.
        m=compactness(r,k)
        direct=1-integrate(r,k,0)
        print("k=%.0g  2m/r=%12.6f  via raw=%12.6f"%(k,m,direct))
        assert abs(m-direct)<1e-6*(1+abs(m))
    assert m>1
    k=1e5
    r=brentq(lambda x:compactness(x,k)-1,1.,10.,xtol=1e-12)
    xgrid=np.r_[np.linspace(-1,1,1001),np.linspace(-25,25,4001)/k]
    profile=np.array([density(z,r,k)[2] for z in xgrid])
    print("zero mean at r=%.10g, normalized expansion sampled [%.5g, %.5g]"
          %(r,profile.min(),profile.max()))
    assert profile.min()<0<profile.max()
    assert abs(1-integrate(r,k,0)-1)<1e-5
    outer=100*k*k
    assert min(density(z,outer,k)[2] for z in xgrid)>0
    print("outer cut passed positivity check on both angular scales")
    for r in [1,.1,.01,.001]:
        print(f"r={r:g}, shear coefficient {integrate(r,k,3)/2:.6g}, "
              f"r times mass {r*r*compactness(r,k)/2:.8g}")



def symbolic():
    a,d,c,ap,app,p,q=sp.symbols('a d c ap app p q')
    l=d+a
    m=d-a
    r2=d*d-a*a
    zeta0=a*ap/d
    w=(zeta0-ap-2*c*a)/l
    zeta=-zeta0/d-w
    principal=r2/l**2
    def drv(expr,P):
        return (expr.diff(a)*ap+expr.diff(ap)*app+
                expr.diff(d)*(zeta0+r2*P/d)-expr.diff(c)*(1+c*c)+expr.diff(p)*q)
    def raw(W,P):
        return d*((1-W*W)*d/r2-drv(W,P)/l-c*W/m+W*W/l)
    expected=raw(w,0)-principal*q-(drv(principal,p)+c*principal)*p \
             -2*zeta*principal*p-a*a/d**2*principal*p*p
    assert sp.factor(raw(w+m/d*p,p)-expected)==0
    # The leading coefficient of the meridional derivative squared.
    expr=d*d/r2*(1+w**2)+zeta0*w/l
    assert sp.factor(expr.diff(ap,2)/2-m/l**2*(1/l-a/d**2))==0
    # Derivative of the Hawking mass vs the integrated vacuum flux.
    # Replace the derivative of the integrated form by the derivative of
    # the raw form and subtract its total angular divergence analytically
    # or use the independent numerical check below.
    print("exact graph-cut comparison and high-frequency coefficient passed")


def flux():
    for k in [6.,140.,1e4]:
        for r in [1.,2.3]:
            # The derivative of the sphere integral uses the smooth IBP form.
            h=2e-4*r
            def mass(x):
                return x*compactness(x,k)/2
            grad=(mass(r-2*h)-8*mass(r-h)+8*mass(r+h)-mass(r+2*h))/(12*h)
            rhs=integrate(r,k,4)
            err=abs(grad-rhs)/max(abs(grad),1)
            assert err<2e-6,(k,r,grad,rhs)
            print("k=%g r=%g mass derivative=%+.7g, flux=%+.7g"%(k,r,grad,rhs))

if __name__=="__main__":
    symbolic()
    run()
    flux()
