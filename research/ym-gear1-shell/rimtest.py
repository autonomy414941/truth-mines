"""Rational checks for the high-pass criterion. No interacting fit."""
from fractions import Fraction as F
from math import factorial, isqrt
from pressureband import p as pi,P as PI,need,ebounds,logbounds
def exp(x):
    r=F(x)
    need(r>=0)
    m=max(1,int(r)+1)
    l,h=ebounds(r/m,24)
    return l**m,h**m
def rootup(x,h=10**9):
    return F(1+isqrt(int(x*h*h)),h)
def control(k=32):
    P=4*k
    # Pick an integer mode with 32<omega<33.
    n=1+int(32*P/(2*pi))
    lo,hi=2*pi*n/P,2*PI*n/P
    need(32<=lo<hi<=33 and n<=k**11)
    # W(-2k)>1-10^-3, W(2k)<10^-3 for the common taper.
    need(2**(2*k)>1000)
    e=ebounds(1)[0]
    need(2/e+F(1,10)<2)
    # First check both massless free comparisons.
    for name,deg,t,d in [('4D photon',12,1,F('.208')),('5D color singlets',300,2,F('.222'))]:
        need(1+deg/ebounds(PI*t)[1]>ebounds(2*d)[1])
        a=(F('.99')-2/lo)*d
        # p=1, rho=1/2, a=1. Both conjugate modes.
        sq=2*a*a*exp(pi*lo-2*rootup(hi))[0]/P
        print(name,'k',k,'n',n,'seminorm exceeds',isqrt(int(sq)))
        need(sq>10**30)
def skew(k=32):
    # Pole benchmark at q=1+51/(121k). A first-order failure in width.
    P=4*k
    n=1+int(k**4*P/(2*pi))
    lo,hi=2*pi*n/P,2*PI*n/P
    need(k**4<=lo<hi<=k**4+1 and n<=k**11)
    q=1+F(51,121*k)
    tlo,thi=pi/(2*q),PI/(2*q)
    ylo=pi/2-F(1,k*k)
    need(1<q<F(11,10)and 1<tlo<thi<ylo<3*tlo)
    gap=ylo-thi
    # |cos(qy)|=sin(q(y-t))>1/100.
    need(0<q*gap<1 and q*gap*F(5,6)>F(1,100)and q*PI/2<PI/2+1)
    # Integral of exp(-2 cos y cosh x) dx <=2/cos y.
    # cos(y) >= 1/(2 k^2).
    res=pi/ebounds(2)[1]/q
    need(res>F(1,3))
    need(gap*lo>64 and 200*k*k*4/res<2**64)
    need(2**(2*k)>3*hi+64)
    loggain=(pi/2-thi)*lo-rootup(hi)
    need(lo*res/2>rootup(F(P)))
    print('pole k',k,'n',n,'log seminorm exceeds',int(loggain))
    need(loggain>19000)
def convolution():
    # rho=1/2, choose rho'=3/5 and J=3.
    # support for sum of independent U(0,i^(-5/3)/32).
    need((1+F(3,2))/32<F(1,8))
    need(F(3,2)<3-1 and F(3,5)>F(1,2))
    # For the real target, v+epsilon-t+y with t in a density window.
    need(F(1,4)-F(1,8)-F(1,32)>0)
    # The old interval comparison.
    need(496*32<8192**2)
if __name__=='__main__':
    control()
    skew()
    convolution()
