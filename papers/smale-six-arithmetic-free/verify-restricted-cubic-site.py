"""Exact dyadic localisation of the cubic restricted equilateral site."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

Q=1<<48
def check(ok):
    if not ok:
        raise RuntimeError("cubic-site certificate failed")

class I:
    def __init__(self,x,y=None,raw=False):
        if raw:
            self.a,self.b=x,y
            return
        x,y=F(x),F(x if y is None else y)
        self.a=x.numerator*Q//x.denominator
        self.b=-(-y.numerator*Q//y.denominator)
    def __add__(self,t):
        if isinstance(t,J):return NotImplemented
        t=iv(t)
        return R(self.a+t.a,self.b+t.b)
    __radd__=__add__
    def __neg__(self):return R(-self.b,-self.a)
    def __sub__(self,t):return self+-iv(t) if not isinstance(t,J) else NotImplemented
    def __rsub__(self,t):return iv(t)+-self
    def __mul__(self,t):
        if isinstance(t,J):return NotImplemented
        t=iv(t)
        p=[x*y for x in (self.a,self.b) for y in (t.a,t.b)]
        return R(min(p)//Q,-(-max(p)//Q))
    __rmul__=__mul__
    def inv(self):
        check(self.a*self.b>0)
        return R(Q*Q//self.b,-(-Q*Q//self.a))
    def __truediv__(self,t):return self*iv(t).inv() if not isinstance(t,J) else NotImplemented
    def __rtruediv__(self,t):return iv(t)*self.inv()
    def sq(self):
        a=self.a**2;b=self.b**2
        return R((0 if self.zero() else min(a,b))//Q,-(-max(a,b)//Q))
    def sqrt(self):
        check(self.a>=0)
        return R(isqrt(self.a*Q),isqrt(self.b*Q)+1)
    def zero(self):return self.a<=0<=self.b
    def clip(self,t):
        a,b=max(self.a,t.a),min(self.b,t.b)
        if b<a:raise Impossible
        return R(a,b)
    def mag(self):return max(abs(self.a),abs(self.b))
    def __repr__(self):return repr((self.a/Q,self.b/Q))

def iv(x):return x if isinstance(x,I) else I(x)
def R(a,b):return I(a,b,True)
class Impossible(Exception):pass

class J:
    def __init__(self,x,d0=0,d1=0):
        self.x,self.d0,self.d1=iv(x),iv(d0),iv(d1)
    def __add__(self,t):
        t=jet(t)
        return J(self.x+t.x,self.d0+t.d0,self.d1+t.d1)
    __radd__=__add__
    def __neg__(self):return J(-self.x,-self.d0,-self.d1)
    def __sub__(self,t):return self+-jet(t)
    def __rsub__(self,t):return jet(t)+-self
    def __mul__(self,t):
        t=jet(t)
        return J(self.x*t.x,self.d0*t.x+self.x*t.d0,self.d1*t.x+self.x*t.d1)
    __rmul__=__mul__
    def inv(self):
        y=self.x.inv()
        return J(y,-y.sq()*self.d0,-y.sq()*self.d1)
    def __truediv__(self,t):return self*jet(t).inv()
    def __rtruediv__(self,t):return jet(t)*self.inv()
    def sq(self):return J(self.x.sq(),2*self.x*self.d0,2*self.x*self.d1)
    def sqrt(self):
        y=self.x.sqrt()
        return J(y,self.d0/(2*y),self.d1/(2*y))

def jet(x):return x if isinstance(x,J) else J(x)

def physical(x,y,filter=False):
    bary=[1-x-y,x,y]
    if filter:
        bary=[k.clip(I(0,".8")) for k in bary]
    # Covectors of z-P_i in the nonorthogonal unit edge basis.
    g=[(x+y/2,y+x/2),(x-1+y/2,y+(x-1)/2),(x+(y-1)/2,y-1+x/2)]
    D=[(1-bary[i]).sq()-bary[(i+1)%3]*bary[(i+2)%3] for i in range(3)]
    if filter:
        D=[r.clip(I(".04",".84")) for r in D]
    r3=[r*r.sqrt() for r in D]
    raw=[b/(1-v) for b,v in zip(bary,r3)]
    if filter:
        # Masses are raw_i*r3_i; check their normalised physical ranges.
        mu=[a*b for a,b in zip(raw,r3)]
        total=sum(mu)
        for m in mu:
            if (m-I(".11")*total).b<0 or (m-I(".45")*total).a>0:
                raise Impossible
        if all((m-I(".42")*total).b<0 for m in mu):
            raise Impossible
    w=[a/r for a,r in zip(raw,D)]
    hxx=3*sum(wi*a.sq() for wi,(a,b) in zip(w,g))-1
    hxy=3*sum(wi*a*b for wi,(a,b) in zip(w,g))-I("0.5")
    hyy=3*sum(wi*b.sq() for wi,(a,b) in zip(w,g))-1
    det=hxx*hyy-hxy.sq()

    def cubic(kx,ky):
        kn=kx.sq()+kx*ky+ky.sq()
        u=[a*kx+b*ky for a,b in g]
        return sum(wi*(9*ui*kn-15*ui*ui.sq()/r) for wi,ui,r in zip(w,u,D))

    if filter:
        if not det.zero():return 1
        if not cubic(-hxy,hxx).zero():return 2
        if not cubic(hyy,-hxy).zero():return 3
        return 0
    return det,cubic(-hxy,hxx)

B=I(".2149",".2151")
def certify():
    stack=[(I(0,".5"),I(0,".5"),0)]
    counts=Counter()
    while stack:
        x,y,depth=stack.pop()
        if y.b<x.a or x.a+2*y.a>Q:
            counts["permutation"]+=1
            continue
        if B.a<=min(x.a,y.a) and max(x.b,y.b)<=B.b:
            counts["root box"]+=1
            continue
        try:
            why=physical(x,y,True)
        except Impossible:
            why="domain"
        if why:
            counts[why]+=1
            continue
        check(depth<60)
        if x.b-x.a>=y.b-y.a:
            m=(x.a+x.b)//2
            stack.extend([(R(x.a,m),y,depth+1),(R(m,x.b),y,depth+1)])
        else:
            m=(y.a+y.b)//2
            stack.extend([(x,R(y.a,m),depth+1),(x,R(m,y.b),depth+1)])
    expected={"permutation":696,1:16930,"domain":825,3:6898,2:13404,"root box":119}
    check(dict(counts)==expected)
    print("dyadic leaves:",sum(counts.values()),dict(counts))
    # Source: the exact symmetric-axis replay's horizontal-Hessian zero.
    y_axis=I(".49369872754",".49369872755")
    axis_coordinate=(1-2*y_axis/I(3).sqrt())/2
    check(B.a<axis_coordinate.a<=axis_coordinate.b<B.b)
    a,b=physical(J(B,1,0),J(B,0,1))
    A=((I(".0666"),I(".00539")),(I(".2134"),I("-.00539")))
    M=((a.d0,a.d1),(b.d0,b.d1))
    print("derivative intervals:",M)
    for i in range(2):
        row=[I(int(i==j))-sum(A[i][k]*M[k][j] for k in range(2)) for j in range(2)]
        print("row",i,"contraction bound",sum(w.mag() for w in row)/Q)
        check(sum(w.mag() for w in row)<I('.437').a)
    return counts

if __name__=="__main__":
    certify()
