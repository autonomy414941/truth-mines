"""Gaussian transport at a harmonic pin, including the centered gauge correction."""
from itertools import product
from math import pi
import numpy as np
from scipy.special import ive
from stencil import (OFFSETS,E,D,adj,average,check,expq,fresh,gauge,
                     qmul,unit)
from residual_checks import transforms
from torus_chart_checks import adjoint
from gaussian_checks import symbol
from scipy.linalg import null_space


def connector(z):
    n=z.shape[0]
    def take(w,mu):
        return z[np.ix_(*[(np.arange(0,n,2)+x)%n for x in w])][...,mu,:]
    out=np.zeros((n//2,)*4+(4,3))
    p=np.zeros_like(out[...,0,:])
    pref={}
    for w in OFFSETS:
        d=sum(map(abs,w))
        v=np.zeros_like(p)
        for mu in D:
            if w[mu]:
                y=tuple(w-w[mu]*E[mu])
                v+=(pref[y]+w[mu]*take(y if w[mu]>0 else w,mu))/d
        pref[w]=v
        wt=2.**(-4-d)
        p+=wt*v
        for mu in D:
            out[...,mu,:]+=wt*(take(w,mu)+take(w+E[mu],mu))
    return p,out


def gauge_check():
    rng=np.random.default_rng(906)
    n=6
    a=rng.normal(size=(4,3))
    z=rng.normal(size=(n,)*4+(4,3))
    p,f=connector(z)
    slopes=[]
    for t in [.02,.01,.005,.0025]:
        u=qmul(expq(t*z),expq(a*t/n))
        m=average(u)
        h=gauge(unit(m),expq(-t*p))
        linear=qmul(expq(t*f),expq(2*a*t/n))
        unc=abs(unit(m)-linear).max()/t
        v=abs(h-linear).max()/t**2
        print('gauge correction, t, uncorrected linear, corrected quadratic',t,unc,v)
        check(unc>1. and v<8.,'connector sign and angular projection')
        slopes.append(v)
    check(abs(slopes[-1]-slopes[-2])<.1,'quadratic scaling in nonlinear map')


def covariance():
    # Real two-grid restriction with no gauge aliases lost on the
    # transverse output. First use a single color of the exact fine slice.
    n=4
    V=n**4
    d,c=adjoint(fresh(n))
    d=d[::3,::3]
    c=c[::3,::3]
    H=null_space(np.column_stack([d,np.tile(np.eye(4),(V,1))]).T)
    G=H@np.linalg.solve((c@H).T@(c@H),H.T)
    _,C,_=transforms(2)
    d2,_=adjoint(fresh(2))
    d2=d2[::3,::3]
    P=np.eye(64)-d2@np.linalg.pinv(d2)
    U=np.tile(np.eye(4),(16,1))/4
    E0=U@U.T
    A=P@C@G@C.T@P
    check(abs(A@U).max()<1.e-12,'bare Gaussian misses harmonic modes')
    X=np.array(list(product([0,1],repeat=4)))
    for q in pi*X[1:]:
        T=np.kron(np.exp(1j*X@q)/4.,np.eye(4)).T
        ans=T.conj().T@A@T
        gamma=7.
        e,_=symbol(q,2,gamma)
        h=np.exp(1j*q)-1.
        Pr=np.eye(4)-np.outer(h,h.conj())/(abs(h)**2).sum()
        check(abs(ans-Pr@np.diag(e-1./gamma)@Pr).max()<2.e-11,'nonzero transverse aliases')
    _,C1,_=transforms(1)
    check(abs(C1@A@C1.T).max()<1.e-12,'two-step zero-mean restriction')
    check(abs((C1@C1.T).toarray()-.25*np.eye(4)).max()<1.e-12,'one earlier white noise')
    check(abs(A-E0@A@E0).max()>.005,'nonconstant Gaussian is essential')
    print('hard projected rank, mean diagonal, harmonic variance',
          np.linalg.matrix_rank(A,tol=1.e-10),np.trace(A)/64,np.trace(U.T@A@U))


def transfer_bounds():
    # l1 and l2 scalar weights have different stride dependence. Direct
    # Fourier integration tests the pivot at one inverse stride.
    for m in [2,4,8,16,32]:
        n=m*3
        t=2*pi*np.arange(n)/n
        p=2*np.sin(t/2)
        f=np.divide(np.sin(m*t/2),m*np.sin(t/2),out=np.ones(n),where=t!=0)
        s=p[:,None]**2+p[None,:]**2
        u=f[:,None]**6*f[None,:]**4
        v=f[:,None]**4*f[None,:]**4
        row=0.
        for i in range(n):
            a=s[i,:,None,None]+s
            a[a==0]=np.inf
            row+=np.sum(u[i,:,None,None]*v/a)
        var=m*m*row/n**4
        check(.002<var<1.,'bounded row covariance')
        check(abs(m*m*np.mean(u)*np.mean(v))<=1.0001/m**2,'geometric square norm')
        print('m, variance of scalar massless representative, squared row norm',
              m,var,m*m*np.mean(u)*np.mean(v))


def draws():
    # Density of the left log, divided by the three-dimensional isotropic
    # Gaussian density. Keep Haar, Bessel and radial strength factors.
    for b in [1000.,10000.,100000.,1000000.]:
        r=2.2/np.sqrt(b)
        for rho in [1.,1-2/b]:
            g=b*rho/(2*ive(1,b*rho))
            ratio=(g/(2*pi**2)/(b/(2*pi))**1.5*np.sinc(r/pi)**2*
                    np.exp(.5*b*r*r-2*b*rho*np.sin(r/2)**2))
            check(abs(np.log(ratio))<10/b,'Gaussian draw density ratio')
    print('Haar and Bessel angular density checks passed')


def exponents():
    # Untwisted model with any terminal size. A uniform density comparison
    # with Wilson after normalization must retain the logarithmic correction
    # and all twelve harmonic coordinates near the center.
    from fractions import Fraction as F
    for R in [2,8,11,32]:
        N=R**4
        channels=F(3,2)*4*N
        site=F(3,2)*(N-1)
        pivots=F(12,2)
        harmonic=3
        exponent=channels-site-pivots+harmonic
        check(exponent==F(9*N-3,2),'harmonic volume balance')
        check(channels-site-pivots!=exponent,'harmonic partition foil')
    # All shifts have total row mass two, direct spatial derivatives of
    # doubles telescope to a four-term row of column sum 1/4.
    rng=np.random.default_rng(359)
    for n in [4,6,8]:
        u=rng.normal(size=(n,)*4+(4,3))
        p,f=connector(u)
        sq=lambda z:sum(np.sum((np.roll(z,-1,axis=i)-z)**2) for i in range(4))
        check(sq(f)<=sq(u),'critical gradient transport')
        check(np.sum(f*f)<=.25*np.sum(u*u),'second norm')
        check(np.sum(f**4)<=np.sum(u**4),'fourth norm')
        # The support loss from controlling all near-center link variations
        # by their supremum instead of the fourth norm would grow with depth.
        z=np.ones_like(u)
        h=connector(z)[1]
        check(abs(np.sum(h**4)-np.sum(z**4))<1.e-8,'critical fourth-norm equality')
        check(abs(np.max(h)/np.max(z)-2)<1.e-12,'max norm grows')
    print('absolute volume exponents and sharp fourth-norm control passed')


if __name__=='__main__':
    gauge_check()
    covariance()
    transfer_bounds()
    draws()
    exponents()
