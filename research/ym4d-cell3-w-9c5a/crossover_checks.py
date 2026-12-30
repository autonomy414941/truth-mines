"""Resummed harmonic response of the centered kernel on weak Wilson tori."""
from math import pi
import numpy as np
from scipy.integrate import quad
from scipy.special import roots_genlaguerre, ive
from stencil import (average, check, expq, fresh, gauge,
                     norm, qmul, unit, ONE)
from torus_chart_checks import adjoint


class Tilt:
    # Condition on the first 3-vector, integrate the other three parallel
    # components exactly. Remaining spacings of the 2x3 Gaussian Gram eigenvalues
    # are independent Exp(1) and twice Gamma(2,1).
    def __init__(self,alpha,n):
        self.lam=4/alpha**2
        x,s=roots_genlaguerre(n,0.)
        y,t=roots_genlaguerre(n,1.)
        self.x=x[:,None]
        self.y=self.x+2*y
        self.w=s[:,None]*t

    def density(self,r):
        a=self.lam
        R=1+a*r*r
        x,y=self.x,self.y
        return np.sum(self.w*np.exp(-.5*a*x*y/R**2)/np.sqrt(
            (1+a*x/R)*(1+a*y/R)*(1+a*(x+y)/R)))/R**3

    def integrate(self,t,k=0):
        def f(r):
            if t:
                p=r/t*np.exp(-.5*(r-t)**2)*(-np.expm1(-2*r*t))
            else:
                p=2*r*r*np.exp(-r*r/2)
            return self.density(r)*(1+self.lam*t*t)**3*p*r**k/np.sqrt(2*pi)
        return quad(f,max(0.,t-12),t+12,epsabs=5.e-14,epsrel=1.e-11,limit=160)[0]


def profile():
    for alpha in [1.,2.,4.,8.,16.]:
        m=Tilt(alpha,84)
        z=m.integrate(0.)
        j=1-m.integrate(0.,2)/(3*z)
        print('alpha, unnormalized Z, susceptibility, one loop',alpha,z,j,24/alpha**2)
        check(0<j<min(1.,24/alpha**2),'resummed susceptibility')
        prev=0.
        for t in [.03,1.,3.,9.,25.,160.]:
            r=m.integrate(t)
            g=3*np.log1p(m.lam*t*t)
            phi=g+np.log(z/r)
            check(prev<phi<min(g,.5*t*t*j),'monotonic and below quadratic and Gaussian')
            if t==.03:
                check(abs(2*phi/t**2-j)<.0002,'susceptibility by finite difference')
            if t==3.:
                alt=Tilt(alpha,128)
                a=g+np.log(alt.integrate(0)/alt.integrate(t))
                print('  t=3, exact, one loop, quadrature change',phi,g,a-phi)
                check(abs(a-phi)<.001,'independent quadrature order')
            prev=phi
        check(r>1.,'putative lower bound by one-loop plus log Z fails')
        check(abs((r-1)*t*t-9.)<.15,'universal large-angle correction')
        print('  t=160, scaled large-angle correction',(r-1)*t*t)


def trees():
    # The norm-independent tree integration bound uses normalization even
    # at zero means. The vMF amplitude asymptotic by itself is not uniform.
    for k in [2.,12.,128.,2048.]:
        def g(y):
            return y/(2*ive(1,y)) if y else 1.
        for rho in [0.,1.e-6,.2,.94,1.]:
            h=k*rho
            val=quad(lambda a:2/pi*np.sin(a)**2*np.exp(-h*(1-np.cos(a)))*
                         g(h),0.,pi,epsabs=1.e-11)[0]
            check(abs(val-1)<2.e-11,'strip an arbitrary tree edge')
        check(k**1.5/g(k)<1.1,'tree bound')
    n=2
    u=fresh(n)
    G,_=adjoint(u)
    Dr=G[:,3:]
    N=n**4
    p=np.indices((n,)*4)
    s=4*np.sin(pi*p/n)**2
    theory=3*(np.log(s.sum(axis=0).reshape(-1)[1:]).sum()-np.log(N))
    check(abs(np.linalg.slogdet(Dr.T@Dr)[1]-theory)<1.e-10,'rooted tree volume')
    rng=np.random.default_rng(273)
    y=rng.normal(size=(n,)*4+(4,3))
    a=rng.normal(size=(4,3))
    b=y-y.mean(axis=(0,1,2,3))
    proj=lambda x: x.flatten()-Dr@np.linalg.lstsq(Dr,x.flatten(),rcond=None)[0]
    h=np.sqrt(N)*y.mean(axis=(0,1,2,3))
    c=proj(y-a/n)
    check(abs(c@c-proj(b)@proj(b)-np.sum((h-n*a)**2))<1.e-10,'constant and hard split')
    print('tree bound and terminal orthogonal splitting passed')


def propagate():
    # Genuine centered means at two steps, sign seams, noncommuting
    # background, and small noise. The sign flip must propagate exactly.
    rng=np.random.default_rng(371)
    a=rng.normal(size=(4,3))
    n=8
    for t in [.02,.01,.005]:
        u=qmul(fresh(n),expq(t*a/n))
        mask=(np.indices((n,)*4)[0]==n-1)
        u[mask,0,:]*=-1
        for j in range(2):
            y=average(u)
            u=unit(y)
        exact=qmul(fresh(2),expq(t*a/2))
        exact[np.indices((2,)*4)[0]==1,0,:]*=-1
        err=abs(u-exact).max()
        print('two-step sign transport, amplitude and normalized error',t,err/t**3)
        check(err<3*t**3 and err>1.e-10,'sign transport and noncommuting correction')
    # Large rotations of the input can be invisible on the retained roots.
    g=unit(rng.normal(size=(n,)*4+(4,)))
    g[::2,::2,::2,::2]=ONE
    u=gauge(fresh(n),g)
    check(abs(average(u)-fresh(n//2)).max()<1.e-12,'global gauge foil')
    check(np.max(norm(u-ONE))>1.9,'bare link distances are not orbit distances')


if __name__=='__main__':
    trees()
    propagate()
    profile()
