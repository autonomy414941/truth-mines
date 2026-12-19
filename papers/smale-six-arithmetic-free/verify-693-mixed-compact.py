#!/usr/bin/env python3
"""Outward-rounded fixed-point verification for the mixed type 693 branch."""
from fractions import Fraction
from math import isqrt
from sys import argv
N=1<<56

class I:
    def __init__(self, x, y=None):
        a=Fraction(x); b=Fraction(x if y is None else y)
        self.a=(a.numerator*N)//a.denominator
        self.b=-(-b.numerator*N//b.denominator)
    @classmethod
    def raw(cls,a,b):
        x=object.__new__(cls); x.a=a;x.b=b;return x
    def __add__(x,y):
        if not isinstance(y,I): y=I(y)
        return I.raw(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):
        return I.raw(-x.b,-x.a)
    def __sub__(x,y):
        return x+-asI(y)
    def __rsub__(x,y):
        return asI(y)+-x
    def __mul__(x,y):
        y=asI(y)
        p=[a*b for a in (x.a,x.b) for b in (y.a,y.b)]
        return I.raw(min(p)//N,-(-max(p)//N))
    __rmul__=__mul__
    def inv(x):
        assert x.a*x.b>0
        return I.raw(N*N//x.b,-(-N*N//x.a))
    def __truediv__(x,y):
        return x*asI(y).inv()
    def __rtruediv__(x,y):
        return asI(y)*x.inv()
    def sqrt(x):
        assert x.a>=0
        return I.raw(isqrt(x.a*N),1+isqrt(x.b*N))
    def haszero(x):
        return x.a<=0<=x.b

def asI(y):return y if isinstance(y,I) else I(y)
def sq(x):return x*x
def rt3(x):return x*x.sqrt()
def inverse_z_displacement(f):
    # Solve d*(1-(1+d)^(-3/2))=f, d=Z-1, pointwise monotone.
    def bound(which):
        target=(f.a,f.b)[which]
        if target<=0:return 0
        lo=0; hi=2*N+target
        for _ in range(55):
            mid=(lo+hi)//2
            x=I.raw(mid,mid)
            y=x*(1-1/rt3(1+x))
            if y.b<target:lo=mid
            elif y.a>target:hi=mid
            else:break
        return (lo,hi)[which]
    return I.raw(bound(0),bound(1))

def survives(s,ks,js):
    K,J=1+ks*s,js+1/s
    Y=(1+K)/(2*K);h=1-1/J; W=h*Y
    a,b,p,t,mS=1/sq(1+K),1/sq(K),1/sq(s),1/sq(J*s),1/sq((J-1)*s)
    f=(-b*(1/rt3(h)-1)+(1+1/rt3(h))/K.sqrt())/(Y.sqrt()*a*J)
    if f.b<=0:return False
    Zm=inverse_z_displacement(f); Z=1+Zm
    d=J*Zm; V=1+d
    # inverse squared distances AB,AQ in the double limiting chart.
    BU=d/(V*(d+Y)); QB=d/(V*(d+K*Y))
    # Squaring on ranges beginning at 0 has lower bound 0;
    # sqrt outward rounding produces nonnegative bounds.
    Bu3=rt3(BU); Qb3=rt3(QB)
    CS=-a*d+(b+K)*Y
    ES=-a*d+(b+1/K.sqrt())/Y.sqrt()
    CB=-a*V*Y-d*(mS*Y+t*W)
    EB=-d*(mS/Y.sqrt()+t/W.sqrt())
    MA=a+b+p+1+t+mS
    CA=MA*d+CS
    EA0=d*(p/rt3(V)+mS+t/rt3(Z))
    for eb in (1,-1):
        BS=EB-eb*a*V*Y*Bu3
        if not (BS*CS-ES*CB).haszero(): continue
        for eq in (1,-1):
            EA=EA0 + d/V*(eb*b*BU.sqrt()+eq*QB.sqrt())
            if (EA*CS-ES*CA).haszero(): return True
    return False

def scan(ks,js,right,maxdepth=50):
    work=[(Fraction(1,1000),Fraction(right),0)]
    count=0; remaining=[]
    while work:
        a,b,n=work.pop();count+=1
        try:
            if not survives(I(a,b),ks,js): continue
        except AssertionError:
            pass
        if n>=maxdepth:
            remaining.append((float(a),float(b)))
            if len(remaining)>64:break
        else:
            mid=(a+b)/2
            work.extend(((a,mid,n+1),(mid,b,n+1)))
    print(ks,js,"checks",count,"unresolved",len(remaining), remaining[:4],flush=True)
    return not remaining

if __name__=='__main__':
    results=[scan(1,1,1000),scan(1,-1,Fraction(4999,10000)),
             scan(-1,1,Fraction(999,1000)),scan(-1,-1,Fraction(4999,10000))]
    assert all(results)
