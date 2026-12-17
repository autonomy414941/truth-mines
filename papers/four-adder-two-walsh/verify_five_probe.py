#!/usr/bin/env python3
"""Exact constants for the five-replica probe and its L3 bound."""
from fractions import Fraction as F
from verify_conditional_two_row import Q, require

def pw(x,n):
    y=Q(1)
    for _ in range(n): y=y*x
    return y
def gt(a,b):return (a-b).sign()>0

Z,a,b,c=Q(18,6),Q(6),Q(-2,2),Q(-14,6)
b2=b*b
# Q4=C/b^2 = (c Z)/(b^2).
Q4=c*Z
w3num=Q4-b2; w3den=72*b2
w1num=9*b2-Q4; w1den=8*b2
w0num=Q4-b2
w0den=9*b2
require(gt(w1num,Q()),"positive atom weights")
for num,den,l,u in [
    (w3num,w3den,F(237709,10**7),F(237710,10**7)),
    (w1num,w1den,F(786061,10**6),F(786062,10**6)),
    (w0num,w0den,F(190167,10**6),F(190168,10**6))]:
    require(gt(num,den*l) and gt(den*u,num),"latent probability brackets")
# Square the scaled probe amplitudes; p^2=A^2/b and r=Z/(3b).
V1n=a*a*pw(27*b-Z,2)*pw(w1den,2)
V1d=b*Z*pw(24*b,2)*pw(w1num,2)*F(23,25)**2
V3n=a*a*pw(Z-3*b,2)*pw(w3den,2)
V3d=b*Z*pw(72*b,2)*pw(w3num,2)*F(23,25)**2
for num,den,l,u in [
   (V1n,V1d,F(558220,10**6),F(558221,10**6)),
   (V3n,V3d,F(3240215,10**6),F(3240216,10**6))]:
    require(gt(num,den*l*l) and gt(den*u*u,num),"scaled probe amplitude brackets")
require(gt(34*b2,10*Q4),"ordinary moment-six bound")
require(gt(a,pw(Z,1)*F(23,25)**21),"probe interpolation")
require(gt(pw(a,10)*pw(Z,11),pw(5*b,21)),"ordinary interpolation")
require(gt(pw(b,2)*Z,pw(a,3)),"three-probe L2 interpolation")
require(gt(pw(a,3)*Z,pw(3*b,4)),"three-probe L4 interpolation")

w3=F(237710,10**7);w3lo=F(237709,10**7)
w1=F(786062,10**6);w0=F(190168,10**6)
V1=F(558221,10**6);V3=F(3240216,10**6)
require(w1*V1**2+w3*V3**2 < F(1,2),"probe low-ratio branch")
def Fmid(t):return 1-w3lo+3*w1*V1**2*t*t+w3*((V3*t)**3+3*V3*t)
def Fhigh(t):return w0*t**3+w1*(V1**3+3*V1*t*t)+w3*(V3**3+3*V3*t*t)
for lo,hi,fn in [(F(308,1000),F(1794,1000),Fmid),(F(0),F(559,1000),Fhigh)]:
    stack=[(lo,hi)]
    zero=0
    while stack:
        s,t=stack.pop()
        if (1+s*s)**3>fn(t)**2:
            zero+=1
        else:
            require(t-s>F(1,2**25),"probe interval did not close")
            m=(s+t)/2
            stack.extend([(s,m),(m,t)])
    print("PASS: probe L3 branch",zero)
s=F(22,25)
marg=6*s*(1-F(566,1000))-F(3,2)*s*s-9*F(484,1000)**3-F(3,2)*F(386,1000)**3
loss=24*F(1,2**16)+36*s*F(1,2**12)+24*s*F(1,2**24)
require(marg-loss-F(3,2)*s**3/F(2**48)>0,"pointwise near-mask margin")
require(marg-loss-(6*s-F(3,2)*s*s)/1000>0,"L2 near-mask margin")
print("PASS: both near-mask Fenchel margins")

require(gt(pw(a,4),9*pw(b,4)), "ordinary L8/3 full-energy scale")
require(gt(b*Z,2*pw(a,2)), "unweighted cubic probe L3")
require(gt(pw(a,11)*pw(b,20)*pw(Z,9),pw(a,40)), "odd cubic probe energy scale")
require(gt(pw(a,9)*pw(Z,11),pw(5*b,20)), "even cubic row energy scale")
for root_eta,pointwise in [(F(1,1024),True),(F(1,1250),False)]:
    eta=root_eta**2
    loss=(18*eta+9*s*(eta+2*root_eta)
          +F(3,2)*s*(5*root_eta+10*root_eta**3+root_eta**5))
    loss+=(F(3,2)*s**3*eta if pointwise else (6*s-F(3,2)*s*s)/1000)
    require(marg>loss,"improved role-sensitive near-mask margin")
print("PASS: role-sensitive cubic scales and improved robustness")
