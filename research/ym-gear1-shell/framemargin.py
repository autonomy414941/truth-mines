"""Rational harmonic section angular bounds with a scalar interval certificate."""
from fractions import Fraction as Q
from math import isqrt
def root(x):
    K=10**16
    if x<0:raise ArithmeticError("range")
    return Q(isqrt((x.numerator*K*K)//x.denominator)+1,K)
def pressure(t):
    return root(1-2*t/3)+root(t/3)
def verify(x,a,c,e):
    # a bounds the product N times sharp Sobolev, squared
    # c is additive price error, e bounds the sum of radial and angular errors
    ans=Q(0)
    for i in range(4096):
        t=Q(i,4096)
        w=min(Q(1,2),t+Q(1,4096))
        p=pressure(w)
        u1=root(Q(3,2)*(1-x)+x*p*p)+c
        v=(Q(15,8)-Q(3,4)*t+e)*u1
        ans=max(ans,a*v*v)
    if ans>=1:raise ArithmeticError(("no exclusion",float(ans)))
    print("x",float(x),"squared bound",float(ans))
if __name__=='__main__':
    verify(Q(3,10),Q(9,44),Q(1,500),Q(1,200))
    verify(Q(11,35),Q(9,44),0,0)
    verify(Q(1,1),Q(9,44),Q(1,40),Q(3,50))
