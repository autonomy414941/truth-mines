"""Sinc integral tests, scale separation, and analytic comparison laws.
The comparison is not a lattice partition evaluation.
"""
from math import comb,factorial,log,cos,pi,exp
from fractions import Fraction
import mpmath as mp
import numpy as np
from check_prefactor_cap import c,p,alpha,need,near

a0=log(2)**p/4
K=1/a0
sigma=(log(4/c)+.5)/a0


def norm(N):
    # Fourier inversion of 2N independent uniform variables on [-1,1].
    s=sum((-1)**k*comb(2*N,k)*(2*N-2*k)**(2*N-1) for k in range(N))
    return mp.pi*s/(2**(2*N-1)*factorial(2*N-1))


def H(N,z):
    # Exact entire primitive via numerical straight-segment quadrature.
    # Only use with bounded test values. The bound for the large
    # complex domain uses horizontal contours instead.
    return mp.mpf('.5')+z*mp.quad(lambda u:mp.sinc(z*u)**(2*N),
                                  [0,mp.mpf('.2'),mp.mpf('.6'),1])/norm(N)


def integral():
    mp.mp.dps=60
    for N in (1,2,4,8,12):
        Z=norm(N)
        need(1/mp.sqrt(N)<Z<4/mp.sqrt(N))
        near(H(N,0),.5)
        vals=[H(N,mp.mpf(x)) for x in (-4,-1,0,1,4)]
        need(0<vals[0] and vals[-1]<1 and all(a<b for a,b in zip(vals,vals[1:])))
        for a,b in zip(vals,reversed(vals)):
            near(a+b,1,1.e-26)
        need(vals[0]<=mp.mpf(4)**(1-2*N)*mp.sqrt(N)/(2*N-1))
        # Merely taking a cosine gate large on the imaginary edge
        # would not suppress a growing polynomial prefactor.
        for z in [mp.mpc(-4,.03),mp.mpc(-4,.6),mp.mpc(2.2,1.5),mp.mpc(4,.3)]:
            q=H(N,z)
            top=2*mp.exp(3*N*abs(z.imag))
            if z.real<=-2:
                top=mp.sqrt(N)*mp.exp(2*N*abs(z.imag))*abs(z.real)**(1-2*N)/(2*N-1)
            need(abs(q)<=top and abs(q-H(N,z.conjugate()).conjugate())<mp.mpf('1e-38'))
        print("N",N,"left tail",mp.nstr(vals[0],8),"normalization",mp.nstr(Z,9))


def area():
    # q0 = K A exp(-sigma A) exp(2 n u) tanh^n.
    near((.5-sigma*a0)-log(c),-log(4))
    need(sigma>.00001+2*K/.9)
    ok=0
    for y in np.linspace(0,pi/4,101):
        for x in np.r_[np.linspace(0,2,91),np.geomspace(2.,300.,51)]:
            z=x+1j*y
            # The local logarithm from the right half.
            d=z+np.log1p(np.exp(-2*z))
            u=np.exp(-2*d)
            a=u*d**p
            need(abs(np.tanh(z))<=1+1.e-13)
            need(d.real>=log(2)/2-1.e-13 and abs(d.imag)<=pi/4+1.e-13)
            need(a.real+1.e-260>=.99999*u.real*d.real**p)
            need(abs(np.angle(u))<=pi/2+1.e-12)
            need(a.real>0 and 2*u.real<sigma*a.real/2)
            ok+=1
    print(ok,"unit-strip points. K",K,"sigma",sigma)
    # Test exact real positivity on the entire ray by the scalar bounds.
    for t in np.geomspace(1.e-9,100.,501):
        need(K*t*exp(-sigma*t)/.9+.5*exp(-2*sigma*t)<.5)


def cancellation():
    # On polynomial w the extra factor exp(2nu)tanh^n cancels the
    # first exponential, even for exponentially accurate real tests.
    mp.mp.dps=110
    alpha_m=mp.mpf(51)/121
    for t in [12,35,90]:
        for w in [t,mp.mpf('.5')*t*mp.log(t),mp.mpf(t)**3]:
            s=t+alpha_m*mp.log(t)-mp.log(w)/2
            n=mp.exp(2*t)
            d=s+mp.log1p(mp.exp(-2*s))
            u=mp.exp(-2*d)
            A=n*u*d**(2*alpha_m)
            want=w*(s/t)**(2*alpha_m)
            diff=n*(2*u+mp.log1p(-4*u)/2)
            need(abs(diff)<6*n*u**2 and abs(A-want)<4*want*mp.exp(-2*s))
            if t>=35:
                need(abs(A-want)+abs(diff)<mp.exp(-t))
            # Without the correction, the error in the exponent
            # is not bounded even though the area ratio converges.
            if w==t**3:
                need(n*mp.log1p(-4*u)/2<-t)
    print("leading coefficient and exponential correction at 9 real points")


def gates():
    # Scaled numerical inequalities for all regimes. Constants are
    # for this diagnostic, not a claimed optimal strip.
    count=0
    for logT in [30.,50.,100.,200.]:
        for delta in (0.,.5,64/121,.9):
            logX=logT+log(logT)
            logN=log(20*logT) if delta==0 else delta*logX
            D=1.e5
            logR=(logN+2*logX+log(1.e4*D))/3
            for logw in np.linspace(logR,3*logT,80):
                for theta in np.linspace(0,pi/2,25):
                    # Ratio of 3N |Im tau| to r cos theta, with
                    # cancellation before taking endpoint values.
                    loss=6*D*exp(logN+2*logX-3*logw)*abs(np.sin(theta))
                    need(loss<=.001)
                    if logw<=logX+log(100.) and cos(theta)<.25:
                        v=4+D*exp(2*(logX-logw))*cos(2*theta)
                        need(v< -4)
                    count+=1
    # The unscaled real factor also blows up at the closed boundary.
    print(count,"scaled gates. Reversing the sign destroys the negative-axis tail.")
    for x in [1.,2.,3.,4.]:
        need(4+1.e5/x**2>4)


if __name__=="__main__":
    integral()
    area()
    cancellation()
    gates()
