"""Independent arithmetic of scalar-ray sums and the small plane-cubic trace."""
from fractions import Fraction as Q
from itertools import product
from math import comb,exp,pi
from conetests15 import allpoints,basis,form
from collections import Counter
import sympy as sp
def gs(q,c,X,T,v):
    def C(k):
        return (1-q*X)*(1+c*sum(X**i for i in range(1,k+1))+X**k*v)
    def N(y):
        return (1-T)*y+T*(1-q*X)*(1+(c-1)*X)
    assert N(C(0))==(1-q*X)*(1+(c-1)*X*T+(1-T)*v)
    j=6
    assert (1-T)*(1-X*T)*sum(T**l*C(l) for l in range(j))==N(C(0))-T**j*N(C(j))
    return [C(i) for i in range(j)]
def local(w,p,j):
    A=[[]]+[[basis(t,x,y,O,3,p**l) for t,x,y,O in allpoints(w,3,p,l)] for l in range(1,j+1)]
    q=Q(1,p);c=q*len(A[1]); X=Q(11,13);T=Q(7,8)
    z=0
    for k in range(1,j+1):assert q**k*len(A[k])==c
    for y in product(range(-2,3),repeat=3):
        if all(t%p==0 for t in y):continue
        rho=[0]+[sum(form(y,P)%p**l==0 for P in A[l]) for l in range(1,j+1)]
        for s in range(min(j,6)):
            v=sum(rho[l]*(q*X)**l for l in range(1,j+1-s))
            C=gs(q,c,X,T,v)[s]
            e=(1-q*X)*(1+sum(sum(form(y,P)*p**s%p**l==0 for P in A[l])*(q*X)**l for l in range(1,j+1)))
            assert C==e
            z+=1
    return z
def cubic(M,w):
    # Coordinates y=(a,b,c), plane (1,x,y), monic short Weierstrass.
    bins=Counter();Y=sp.symbols("Y");r=0
    for a,b,c in product(range(-M,M+1),repeat=3):
        if not a and not b and not c:continue
        f=(a+b*Y)**2-c*c*(Y**3+w*Y) if c else Y**3+w*Y
        if c:
            pairs=[(q.degree(),m) for q,m in sp.factor_list(sp.Poly(f,Y))[1]]
        elif b:
            v=Q(-a,b)**3+w*Q(-a,b)
            pairs=[(1,1)]+([(1,2)] if not v else [(1,1)]*2 if sp.sqrt(v).is_rational else [(2,1)])
        else:pairs=[(1,3)]
        i=sum(d==1 for d,m in pairs)
        c2=sum(d*m for d,m in pairs)
        assert c2==3
        sym=1
        for _,m in pairs:sym*=1 if m==1 else 2 if m==2 else 6
        bins[tuple(sorted(pairs))]+=1
        for z in [0,1,2,3,5,7]:
            N=1
            for _,m in pairs:N*=comb(m+z,m)
            assert Q(N,1+z)==1+z*i+Q(z*(z-1)*int(all(d==1 for d,m in pairs)),sym)
            r+=1
    print(w,r,"tests",bins)
def phi(t):
    return sum(a*exp(-pi*t*t*4**i) for i,a in enumerate([-1,14,-56,64]))/21
def plane(t,d):
    return sum(a*(sum(exp(-pi*t*t*4**i*j*j) for j in range(-240,241))**d-1) for i,a in enumerate([-1,14,-56,64]))/21
if __name__=="__main__":
    print("ray truncations",sum(local((0,0,0,-34**2,0),p,j) for p,j in [(3,5),(5,4),(7,3),(11,2)]))
    for w in [-17,-34**2,-1]:cubic(5,w)
    for d in (1,2,3):
        assert abs(plane(.03,d)+1)<.001 and abs(plane(4,d))<1e-10
        print("plane",d,plane(.03,d),plane(4,d))
