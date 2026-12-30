"""Numerical diagnostics for two necessary cap scales.

All computations are in the analytic models. No SU(2) integration is
used as evidence for the area law or its finite-size accuracy.
"""
from fractions import Fraction as F
from math import atan,atan2,pi,hypot,cos,sin,log,exp,sqrt
import numpy as np
from scipy.integrate import quad
import mpmath as mp

c=11/(3*pi*pi)
alpha=51/121
p=2*alpha


def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def near(a,b,err=3.e-10):
    need(abs(a-b)<=err*(1+abs(a)+abs(b)),a,b)


def harmonic():
    # A quadrant maps to the upper half-plane by w -> w^2.
    def measure(w,a,b):
        z=w*w
        return (atan((b-z.real)/z.imag)-atan((a-z.real)/z.imag))/pi
    def inner(w,R):
        z=R**2/w**2
        return -2/pi*atan2(2*z.imag,1-abs(z)**2)
    count=0
    for angle in np.linspace(.01,pi/2-.01,33):
        w=cos(angle)+1j*sin(angle)
        near(measure(w,-1.e11,0.),2*angle/pi,1.e-9)
        for R in [.002,.1,.49,.7,.95]:
            u=inner(w,R)
            need(0<u<1)
            if R<.5:
                need(u<2*R**2*sin(2*angle))
            s=4/pi*sum(R**(2*j)*sin(2*j*angle)/j for j in range(1,1201,2))
            near(u,s)
            count+=1
    for x in [100.,1000.,1.e4,1.e6,1.e8]:
        w=1+1j*x
        q=measure(w,x*x/4,4*x*x)
        need(.1<q*x<1)
        # The tails of the imaginary-axis data cost O(1/x+1/T).
        for T in [x,x/log(x),x**.8]:
            z=w*w/x**2
            def integrand(r):
                return 2*r*(1+r*x/T)*z.imag/abs(r*r+z)**2/pi
            h=quad(integrand,0,.5)[0]+quad(integrand,2,np.inf)[0]
            need(0<h<=10*(1/x+1/T))
        for R in [1,x**.5,x/5]:
            need(0<inner(w,R)<4*R**2/x**3)
        # The cap term cannot be estimated by (R/x)^3 before
        # multiplying by its amplitude and using the near-edge angle.
        diag=x+1j*x
        need(inner(diag,1.)>=.1/x**2)
    theta=np.linspace(-pi,pi,1024,endpoint=False)
    pts=1+.5*np.exp(1j*theta)
    meanloss=np.mean(2*np.abs(np.angle(pts))/pi)
    need(.2<meanloss<.22)
    print(count,"arc harmonic measures, real-axis signal, mean loss",meanloss)


def geometry():
    # Actual analytic area, not a constant-coefficient replacement.
    for T in [64.,1024.,1.e6,1.e9,1.e14]:
        X=T*log(T)
        r=np.geomspace(1.,T**3,300)
        for t in np.linspace(0,pi/2,55):
            z=1+(alpha*log(T)-.5*np.log(r)-.5j*t)/T
            a=np.exp(1j*t)*z**p
            b=cos(t)+1/T
            need(np.min(a.real/b)>.28 and np.max(a.real/b)<2.)
        # The imaginary boundary pays a linear r/T attenuation.
        y=X*.01
        z=1+(alpha*log(T)-.5*log(y)-.25j*pi)/T
        loss=(1j*y*z**p).real
        need(.6<loss*T/y<.75)
        # At one unit inside, a linear prefactor still diverges.
        w=1+1j*y
        m=w*((1+(alpha*log(T)-.5*np.log(w))/T)**p)
        print("T",T,"model log modulus",round(float(log(abs(m))-m.real),7),
              "boundary cost",round(float(loss),7))
    # A pure exponential has no such obstruction.
    for y in [2.,40.,100.]:
        need(abs(np.exp(-1j*y))<=1+1.e-14 and abs(1j*y*np.exp(-1j*y))>1)


def accuracy():
    # If the cap is too far right, the Poisson mean of log discrepancy
    # clips the analytic example at the imaginary edge.
    for d in (.1,.5,64/121,.79):
        for T in (1.e10,1.e30,1.e60):
            X=T*log(T)
            R=X**((2+d)/3)
            x=.02*X
            # Check the power balance without subtracting tiny quantities.
            near(log(R**3/x**3)-(d-1)*log(X),-3*log(.02))
            need(x**(d-1)>0)
    shift=F(51,121)-F(5,12)
    need(shift==F(7,1452) and 6*F(51,121)-2==F(64,121))
    # For d=1/2 the sign reversal at the original cap is very late.
    def margin(s):
        return (p-5/6)*s-5/6*log(s)
    a,b=100.,1000.
    need(margin(a)<0<margin(b))
    for _ in range(60):
        m=(a+b)/2
        if margin(m)>0:
            b=m
        else:
            a=m
    print("perimeter threshold alpha - 5/12",shift,"large crossover log T",a)
    print("margins log T=10,100,1000,10000",
          [round(margin(t),6) for t in (10,100,1000,10000)])


def null_test():
    # Fourier and gate tests need the exact actual area including the
    # log-log shift. Freezing the slow factor can create an apparent
    # polynomial prefactor on the test window.
    mp.mp.dps=180
    for s in [12,30,80,300]:
        T=mp.exp(s)
        x=T*s
        r=x*(1+(mp.mpf(51)/121*s-mp.log(x)/2)/T)**(mp.mpf(102)/121)
        # The change of the exponent on this mesoscopic window is
        # order (log T)^2, not bounded, although the ratio tends to 1.
        need(abs((x-r)/s**2)>.06)
    print("rate-freezing counterexample and pure exponential tested")


if __name__=="__main__":
    harmonic()
    geometry()
    accuracy()
    null_test()
