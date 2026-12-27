"""Signed reduction test for rational classes; the full Selmer dimension
away from 2 is not assumed. Pure arithmetic on short integral equations."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from sympy import primerange
from functools import lru_cache
def point_group(D,p):
    pts={None}
    r={}
    for y in range(p):r.setdefault(y*y%p,[]).append(y)
    for x in range(p):
        for y in r.get((x**3-D*x)%p,[]):pts.add((x,y))
    return pts
def add(D,p,P,R):
    if P is None:return R
    if R is None:return P
    x,y=P;t,u=R
    if x==t:
        if (y+u)%p==0:return None
        m=(3*x*x-D)*pow(2*y,-1,p)%p
    else:m=(u-y)*pow(t-x,-1,p)%p
    X=(m*m-x-t)%p
    return (X,(m*(x-X)-y)%p)
def mul(D,p,a,P):
    R=None
    while a:
        if a%2:R=add(D,p,R,P)
        P=add(D,p,P,P);a//=2
    return R
def reduce(p,P):return (P[0]%p,P[1]%p)
def frob(p,D,d,B):
    if d==p or p in [2,17] or (p-1)%d:return
    E=point_group(D,p)
    if len(E)%d**2:return
    dE={mul(D,p,d,P) for P in E}
    if len(E)!=d*d*len(dE):return
    tab={}
    for P in E:
        if P in tab:continue
        i=len(tab)
        for Q in dE:tab[add(D,p,P,Q)]=i
    assert len(tab)==len(E)
    def sig(v):
        P=add(D,p,mul(D,p,v[0],reduce(p,B[0])),mul(D,p,v[1],reduce(p,B[1])))
        x=tab[P];y=tab[mul(D,p,d-1,P)]
        return min(x,y)
    return {v:sig(v) for v in product(range(d),repeat=2)}
def test(D,d,B):
    V=list(product(range(d),repeat=2))
    pairs={(x,y) for x in V for y in V if x!=y and x!=tuple(-z%d for z in y)}
    checks=len(pairs);pr=[];cross=False
    for p in primerange(3,30000):
        if not pairs:break
        t=frob(p,D,d,B)
        if not t:continue
        if len(set(t.values()))==(d*d+1)//2 and not pr:
            # defer a single injective coordinate to test mixed signs
            pr1=[p]
            continue
        rest={(x,y) for x,y in pairs if t[x]==t[y]}
        if len(rest)<len(pairs):
            pr.append(p)
            if rest:cross=True
            pairs=rest
    if pairs:
        first=next(p for p in primerange(3,30000) if (z:=frob(p,D,d,B)) and len(set(z.values()))==(d*d+1)//2)
        pr.append(first);pairs=set()
    assert not pairs
    C=[frob(p,D,d,B) for p in pr]
    assert all(all(t[x]==t[y] for t in C)==(x==y or x==tuple(-a%d for a in y)) for x in V for y in V)
    print("D",D,"d",d,"V",pr,"non-antipodal pairs distinguished",checks)
def loc(D,p):
    v=[None]+list(range(p))
    r=[0]+[pow(x**3-D*x,(p-1)//2,p) for x in v[1:]]
    N=r.count(p-1)
    ap=p+1-len(point_group(D,p))
    assert N>0 and N-r.count(1)==ap
    for j in (1,2):
        m=Q(-ap if j==1 else 1)
        u=[1 if t<p-1 else 1+(m-p-1)/N for t in r]
        assert sum(u)*p**(j-1)==(-ap if j==1 else p)
    return 2*(p+1)
def short(n):
    # Rational directions unique in this range on the projective line mod n.
    t=int(n**.155)
    l=[(a,b) for a,b in product(range(-t,t+1),range(t+1)) if gcd(a,b)==1 and (b or a==1)]
    if n<=2:return 0
    for i,(a,b) in enumerate(l):
        for u,v in l[:i]:
            assert (a*v-b*u)%n!=0
    return len(l)*(len(l)-1)//2
if __name__=="__main__":
    A=[(17,[(-1,4),(-4,-2)]),(34**2,[(-2,48),(-16,-120)])]
    for D,B in A:
        for d in (3,5,7,9,15):test(D,d,B)
        print("local directions:",sum(loc(D,p) for p in primerange(11,1000) if p!=17))
    print("short direction pairs",sum(short(n) for n in range(3,12000)))
