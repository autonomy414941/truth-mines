#!/usr/bin/env python3
"""Exact finite audits of the conditional plaquette argument.
No Monte Carlo. The analytical limits are not supplied by the tests.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial,prod
from collections import defaultdict
from functools import lru_cache

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def scale(a,v):return tuple(a*z for z in v)
def cap(q):a,b,c,d=q;return a,-b,-c,-d
def mul(p,q):
    a,b,c,d=p;w,x,y,z=q
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def mean(v,p):return sum(x*w for x,w in zip(v,p))
def eq(x,y,p):return sum(a*b*w for a,b,w in zip(x,y,p))
def cov(x,y,p):return eq(x,y,p)-mean(x,p)*mean(y,p)
def nm(p):
    t=sum(p)
    return [Q(x,t) for x in p]
unit=[tuple(Q(int(j==i)) for j in range(4)) for i in range(4)]
q8=unit+[cap(x) for x in unit[1:]]+[scale(-1,unit[0])]
assert len(set(q8))==8
def tilt():
    # A bond with unknown unit coefficient v. The four coordinates are allowed to be fully correlated.
    w=[3,7,1,8,5,4,2,6];o=[-1,1,0,-1,0,1,1,-1]
    p=nm(w)
    for A,B in product(q8,repeat=2):
        u=[dot(A,q) for q in q8];v=[dot(B,q) for q in q8]
        # b = log 2
        h=[Q(2)**int(z) for z in u];k=[Q(2)**int(z) for z in v]
        px=nm([a*b for a,b in zip(w,h)])
        py=nm([a*b for a,b in zip(w,k)])
        z=mean(k,p)/mean(h,p)
        d=[l/r for l,r in zip(k,h)]
        assert mean(d,px)==z
        assert mean(o,py)-mean(o,px)==cov(d,o,px)/z
        assert all(dot(x,x)==1 for x in q8)
    # At one orientation the radial derivative vanishes exactly while the tangential one need not.
    v=[unit[1],scale(-1,unit[1])];o=(1,-1)
    p=[Q(1,2)]*2
    assert cov([dot(unit[0],x) for x in v],o,p)==0
    assert cov([dot(unit[1],x) for x in v],o,p)==1
    # Deleting a crossing coupling can create a covariance from variation in the means.
    assert cov((1,-1),(1,-1),p)==1
    assert all(cov((1,-1),(1,-1),q)==0 for q in ((1,0),(0,1)))
    # Every point of an even parity event leaves it on changing any one sign.
    B=list(product((0,1),repeat=8))
    assert sum(sum(v)%2==0 for v in B)==128
    for v in B:
        for i in range(8):assert (sum(v)+1-2*v[i])%2!=sum(v)%2
    print("64 exact reweightings and 3 failed shortcuts")

def C(n,x):
    a=Q(0);b=Q(1)
    for _ in range(n):a,b=b,2*x*b-a
    return b

@lru_cache(None)
def moment(ex):
    # normalized S^3
    if any(x%2 for x in ex):return Q(0)
    return Q(prod(prod(range(1,x,2))for x in ex),prod(range(4,4+sum(ex),2)))
def schur():
    # A,B independent Haar. Integrate both variables by exact sphere moments.
    # Independent rational unit spins s,t,v,w. Verify the direct degree tests by
    # expanding the full polynomial of the two rotations for small n.
    s=(Q(3,5),Q(4,5),0,0);t=(0,Q(5,13),0,Q(12,13))
    v=(Q(1,2),)*4;w=(0,0,Q(7,25),Q(-24,25))
    assert all(dot(q,q)==1 for q in (s,t,v,w))
    e=(0,)*8
    def pol(a,b,n):
        L=[]
        for i,j in product(range(4),repeat=2):
            d=dot(a,mul(mul(unit[i],b),cap(unit[j])))
            if d:L.append((i,4+j,2*d))
        A={};B={e:Q(1)}
        for _ in range(n):
            Z=defaultdict(Q,{k:-t for k,t in A.items()})
            for p,u in B.items():
                for i,j,h in L:
                    r=list(p);r[i]+=1;r[j]+=1
                    Z[tuple(r)]+=u*h
            A,B=B,dict(Z)
        return B
    def grouped(R):
        a=defaultdict(list)
        for k,val in R.items():a[tuple(i%2 for i in k)].append((k,val))
        return a
    A=[grouped(pol(s,t,n)) for n in range(6)]
    B=[grouped(pol(v,w,n)) for n in range(6)]
    for n,m in product(range(6),repeat=2):
        val=Q(0)
        for g,xs in A[n].items():
            for a,i in xs:
                for b,j in B[m].get(g,()):
                    h=add(a,b)
                    val+=i*j*moment(h[:4])*moment(h[4:])
        want=C(n,dot(s,v))*C(n,dot(t,w))/(n+1)**2 if n==m else 0
        assert val==want,(n,m,val,want)
    print("36 two-orientation projection identities (degrees 0..5)")

def degree():
    cnt=0
    for n in range(2,30,2):
        for d in range(2,7):
            for a in product((n,n+1),repeat=d):
                S={0}
                for y in a:S={j for x in S for j in range(abs(x-y),x+y+1,2)}
                assert S==set(range(sum(a)%2,sum(a)+1,2))
                cnt+=1
    # A degree-1 vertex cannot independently carry a nonmatching label.
    assert 0 not in range(abs(0-2),0+2+1,2)
    # All parity assignments on the 3D binary cube.
    V=list(product((0,1),repeat=3))
    masks=[(1<<i)+(1<<j) for i,x in enumerate(V) for j,y in enumerate(V)
        if i<j and sum(a!=b for a,b in zip(x,y))==1]
    reachable={0}
    for m in masks:reachable|={k^m for k in reachable}
    assert reachable=={i for i in range(256) if i.bit_count()%2==0}
    print(cnt,"fusion ranges, 128 exact parity patterns")

def walk():
    o=(0,0,0)
    E=[tuple(int(k==j)*s for k in range(3)) for j in range(3) for s in (-1,1)]
    p={o:1};h=defaultdict(int);M=1
    for n in range(1,31):
        new=defaultdict(int)
        for x,t in p.items():
            h[x]=12*h[x]+t
            new[x]+=6*t
            for z in E:new[add(x,z)]+=t
        M*=12;p=new
        H=h.get
        if n not in (1,2,3,6,12,20,30):continue
        assert sum(p.values())==M
        for x,t in p.items():
            assert 6*H(x,0)-sum(H(add(x,z),0) for z in E)==(x==o)*M-t
        energy=sum((H(x,0)-H(add(x,z),0))**2 for x in p for z in E[::2])
        assert energy==M*H(o,0)-sum(t*H(x,0) for x,t in p.items())
        assert energy<=M*H(o,0)
        assert Q(4*H(o,0),M)<Q("1.01092403943466")
    print("exact lazy walk tests through n=30")
def eig():
    # Rational barriers used at the elliptic transfer step.
    for b in [Q(1,64),Q("0.8018"),Q("1.01092403943466"),Q(2),Q("33.5"),Q(10**12)]:
        lam=2+12/b
        assert lam*lam-3*lam/(b/4)-1>0
    # Even-sector mixing would make vv^T scalar, impossible unless v=0.
    for v in product(range(-3,4),repeat=4):
        r=dot(v,v)
        assert sum((4*v[i]*v[j]-int(i==j)*r)**2 for i,j in product(range(4),repeat=2))==12*r*r
    print("6 barrier checks, 2401 rank obstructions")

if __name__=="__main__":
    tilt();schur();degree();walk();eig()
