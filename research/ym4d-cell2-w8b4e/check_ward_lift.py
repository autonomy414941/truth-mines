"""Exact Laurent tests for a simultaneous left and right Ward lift.
Only standard-library integers, rational numbers and dictionaries are used.
"""
from fractions import Fraction as F
from random import Random

rng=Random(628711)
d=4
o=(0,)*d


class P(dict):
    """Small Laurent polynomials with real rational coefficients."""
    def __init__(self,x=0):
        y=x if isinstance(x,dict) else {o:x}
        super().__init__((k,v) for k,v in y.items() if v)

    def __add__(self,x):
        y=self.copy()
        for k,v in P(x).items():
            y[k]=y.get(k,0)+v
        return P(y)

    __radd__=__add__

    def __neg__(self):
        return P({k:-v for k,v in self.items()})

    def __sub__(self,x):
        return self+(-P(x))

    def __rsub__(self,x):
        return P(x)-self

    def __mul__(self,x):
        u={}
        for k,v in P(x).items():
            for q,w in self.items():
                key=tuple(a+b for a,b in zip(k,q))
                u[key]=u.get(key,0)+v*w
        return P(u)

    __rmul__=__mul__

    def star(self):
        return P({tuple(-x for x in k):v for k,v in self.items()})

    def cut(self,i):
        u={}
        for k,v in self.items():
            key=(*k[:i],0,*k[i+1:])
            u[key]=u.get(key,0)+v
        return P(u)

    def diff(self,i):
        u={}
        for k,v in self.items():
            a=k[i]
            for j in range(min(0,a),max(0,a)):
                key=(*k[:i],j,*k[i+1:])
                u[key]=u.get(key,0)+(v if a>0 else -v)
        return P(u)

    def jet(self):
        return sum(self.values())


Z=[P({tuple(int(j==k) for j in range(d)):1}) for k in range(d)]
h=[z-1 for z in Z]
g=[a.star() for a in h]


def check(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def zeros(n=d):
    return [[P() for j in range(n)] for i in range(n)]


def times(A,h):
    return [sum((w*v for w,v in zip(row,h)),P()) for row in A]


def lift1(x):
    a=x
    y=[]
    for i in range(d):
        y.append(a.diff(i))
        a=a.cut(i)
    check(not a)
    check(sum(u*v for u,v in zip(y,h))==x)
    return y


def syzygy(b):
    n=len(b)
    check(not sum(x*y for x,y in zip(h,b)))
    if n==1:
        check(not b[0])
        return zeros(1)
    r=n-1
    S=syzygy([x.cut(r) for x in b[:r]])
    T=zeros(n)
    A=times(S,h)
    for i in range(r):
        T[i][:r]=S[i]
        T[i][r]=(b[i]-A[i]).diff(r)
        T[r][i]=-T[i][r]
    check(times(T,h)==b)
    return T


def symmetric(a):
    S=zeros()

    def add(i,j,x):
        S[i][j]+=x
        S[j][i]+=x
    for k,x in enumerate(a):
        y=lift1(x)
        for i,v in enumerate(y):
            S[k][i]+=v.jet()
            for j,t in enumerate(lift1(v-v.jet())):
                add(k,i,h[j]*t*F(1,2))
                add(k,j,h[i]*t*F(1,2))
                add(i,j,-h[k]*t*F(1,2))
    check(S==[list(x) for x in zip(*S)])
    check(times(S,h)==a)
    return S


def restore(w):
    u=[-z.star()*x for z,x in zip(Z,w)]
    v=[x.star() for x in w]
    a=[(x+y)*F(1,2) for x,y in zip(u,v)]
    b=[(x-y)*F(1,2) for x,y in zip(u,v)]
    S,T=symmetric(a),syzygy(b)
    B=[[s+t for s,t in zip(x,y)] for x,y in zip(S,T)]
    C=[[-z*x for x in y] for z,y in zip(Z,B)]
    check(times(C,h)==w)
    check([sum(g[i]*C[i][j] for i in range(d)) for j in range(d)]==v)
    return [[(C[i][j]+C[j][i].star())*F(1,2) for j in range(d)]
            for i in range(d)]


def random_poly():
    return P({tuple(rng.randrange(-2,3) for _ in range(d)):rng.randrange(-4,5)
              for _ in range(2)})


def run():
    terms=0
    for _ in range(36):
        R=[[random_poly() for j in range(d)] for i in range(d)]
        H=[[R[i][j]+R[j][i].star() for j in range(d)] for i in range(d)]
        w=times(H,h)
        B=restore(w)
        check(times(B,h)==w)
        for i in range(d):
            for j in range(d):
                check(B[i][j]==B[j][i].star())
                check(H[i][j].jet()==B[i][j].jet())
                terms+=len(B[i][j])
        A=[[H[i][j]-B[i][j] for j in range(d)] for i in range(d)]
        check(not any(times(A,h)))
    # Multiplication of a nonsymmetric linear jet by h can satisfy
    # the scalar compatibility identically while failing symmetry.
    w=[h[1],P(),P(),P()]
    check(w[0].diff(1).jet()==1 and w[1].diff(0).jet()==0)
    failed=False
    try:
        symmetric(w)
    except ArithmeticError:
        failed=True
    check(failed)
    # Multiplying a potential by any curl-curl form is invisible.
    x=sum(v*u for v,u in zip(h,g))
    H=[[int(i==j)*x-h[i]*g[j] for j in range(d)] for i in range(d)]
    check(not any(times(H,h)) and bool(H[0][0]))
    print("36 exact two-sided Laurent lifts,",terms,
          "terms; linear-jet and transverse-kernel tests passed")


if __name__=="__main__":
    run()
