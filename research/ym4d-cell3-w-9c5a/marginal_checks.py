"""Finite part, contour phase and center-angle determinant checks."""
from math import pi, log, sqrt, factorial
import numpy as np
from scipy.special import roots_legendre
from stencil import E, check
from torus_chart_checks import shifts, scalar


def integral(M,angle):
    # Ordered squared singular values x>=y>=z. Substitute y=xu, z=xuw
    # and integrate x exactly. Gauss-Legendre in w and in panels of -log u.
    q,g=roots_legendre(40)
    q,g=(q+1)/2,g/2
    t=np.concatenate([k+q for k in range(0,int(4*log(M))+25)])
    weights=np.tile(g,len(t)//len(g))
    u=np.exp(-t[:,None])
    w=q[None,:]
    f=1+w+u*w
    z=np.exp(1j*angle)*M**4*u*f
    a=2-(z*z+2*z+2)*np.exp(-z)
    small=abs(z)<.1
    a[small]=sum((-1)**k*z[small]**(k+3)/(float(factorial(k))*(k+3))
                 for k in range(12))
    data=2*(1-u)*(1-u*w)*(1-w)/f**3*a
    return weights@(data@g)


def core():
    c=np.euler_gamma+2*log(2.)-4
    for angle in [0.,.67,1.19,-1.37]:
        for M in [4.,16.,64.,256.]:
            ans=integral(M,angle)-4*log(M)
            err=abs(ans-(c+1j*angle))
            check(err<14/M**4+1.e-10,'marginal finite part, including phase')
            check(abs(ans-(c+1j*angle)-4.5*np.exp(-1j*angle)/M**4)
                  < 15/M**8+1.e-10,'first tail correction')
            print('angle, M, subtracted finite part, scaled remainder',
                  angle,M,ans.round(8),round(err*M**4,5))
        if angle:
            check(abs(ans-c)>.6,'real-log foil')


def df(n,w):
    _,p=shifts(n)
    s0=scalar(p[1:])
    return np.exp(np.log(s0/scalar(p[1:]+w/n)).sum())


def coef(n):
    a,b=pi*E[0],pi*E[1]
    x=1
    for w in [a,b,a+b]:
        x*=n*n*scalar(w/n)/df(n,w)
    return x/(32*sqrt(2*pi))


def angular():
    for n in [3,4,8,16,24]:
        w=np.array([.3,-.11,.29,-.43])*pi
        q=w/2
        z=n*np.sin(q/n)
        left=df(n,2*q)**2/np.linalg.norm(z)**4/16
        d=n*n*scalar(w/n)/df(n,w)
        check(abs(left-d**(-2))<1.e-12,'rank-one measure under sine change')
        # Failing to remove the cosine Jacobian leaves n-dependent errors.
        check(abs(left*np.prod(np.cos(q/n))*d**2-1)>1.e-5,'Jacobian foil')
        w0=w*.001
        check(abs(df(n,w0)-1)<2.e-5,'finite part near zero')
        r=coef(n)
        print('n, K = Z0/ZS coefficient, inverse coefficient',n,r,1/r)
        check(.2<1/r<.77,'twist prefactor')
        if n<=4:
            check(1/r<.4,'small-grid extrapolation fails')
        if n>=8:
            check(1/r>.65,'dyadic regime')
    check(abs(1/r-.734)<.015,'finite mesh ratio')
    # Absolute volume assembly.
    s=16*pi**6/8/(2*pi**2)/(2*pi)**3
    check(abs(s-pi/8)<1.e-14,'harmonic measure constant')
    check(abs(2*(2*pi)**1.5/s-32*sqrt(2*pi))<1.e-12,'twist over ordinary constant')


def foil():
    # The limits have different orders if the harmonic integral is replaced
    # by a convergent one. The log is absent in dimension five.
    for d in [4,5]:
        powers=np.arange(4,14)
        q=3-d
        vals=((powers+1)-powers)*log(2.) if q==-1 else (
            2.**((powers+1)*(q+1))-2.**(powers*(q+1)))/(q+1)
        check((vals[-1]>.6)==(d==4),'marginal dimension')
    # The extra finite constant comes from the factor 2 in the
    # lower radius of the angular integral.
    check(abs(2/pi**2*2*pi**2*log(2)-4*log(2))<1.e-12,'radius convention')


if __name__=='__main__':
    core()
    angular()
    foil()
