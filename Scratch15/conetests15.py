"""Explicit elliptic section tests for the scalar multiples of evaluation lines.
No database or class-number input."""
from fractions import Fraction as Q
from math import prod
from cmath import exp,pi
from itertools import product
from functools import cache
def cubic(w,x,y):
    a,b,c,d,e=w
    return y*y+a*x*y+c*y-x**3-b*x*x-d*x-e
@cache
def affine(w,p,j):
    M=p**j
    A=range(p)
    if j==1:
        return [(x,y) for x,y in product(A,A) if not cubic(w,x,y)%p]
    L=M//p
    last=affine(w,p,j-1)
    v=[(x+i*L,y+k*L) for x,y in last for i,k in product(A,A)
         if not cubic(w,x+i*L,y+k*L)%M]
    assert len(v)==p*len(last)
    return v

def allpoints(w,d,p,j):
    M=p**j
    a,b,c,e,f=w
    for x,y in affine(w,p,j):yield (1,x,y,False)
    for t in range(0,M,p):
        eta=1
        for _ in range(j):
            eta=(1+(b*t*t-a*t)*eta+(e*t-c)*t**3*eta**2+f*t**6*eta**3)%M
        z=pow(eta,-1,M)
        assert (z*z+a*t*z*z+c*t**3*z-z**3-b*t*t*z*z-e*t**4*z-f*t**6)%M==0
        yield (t,z,z,True)

def basis(t,x,y,O,d,M):
    return [pow(t,d,M)]+[x**(i//2)*pow(t,d-i,M)%M if i%2==0 else
              y*x**((i-3)//2)*pow(t,d-i,M)%M for i in range(2,d+1)]

def form(v,P):return sum(a*b for a,b in zip(v,P))
def check_split(w,p,d,xvalues,K):
    # product of d sections of degree 1 on the splitting cover.
    # Each linear x-factor has 2 known roots; any unused poles
    # at infinity become additional zeros there.
    n=d-2*len(xvalues)
    assert n>=0
    a,b,c,e,f=w
    for r in xvalues:
        assert any(cubic(w,r,y)==0 for y in range(-600,601))
    h=len(affine(w,p,1))+1
    nt=0
    for j in range(1,K+1):
        M=p**j
        ru=0
        for t,x,y,O in allpoints(w,d,p,j):
            val=pow(t,n,M)*prod(x-r*t*t for r in xvalues)
            if d==5:
                A,B,C,D,E=basis(t,x,y,O,d,M)
                assert all(k%M==0 for k in [B*B-A*D,B*C-A*E,C*D-B*E,
                    C*C+a*B*C+c*A*C-B*(D+b*B)-e*A*B-f*A*A,
                    C*E+a*B*E+c*A*E-D*(D+b*B)-e*B*B-f*A*B])
            # Sum the valuations of all linear factors truncated one at a time.
            ru+=n*int(t%M==0)+sum(int((x-r*t*t)%M==0) for r in xvalues)
            nt+=1
        # For a factor x-r with coincident reductions count individually below.
        if all((a*r+c)**2+4*(r**3+b*r*r+e*r+f) !=0 and
               ((a*r+c)**2+4*(r**3+b*r*r+e*r+f))%p for r in xvalues):
            assert ru==d
    # In a collision, count the actual valuation of the product directly up
    # to K. Equality to d*q/(1-q) minus the remaining valuation tails follows
    # from log additivity. Check the conditional mean with the *actual*
    # rational points and their p-adic distances in each residue disc.
    roots=[(1,r,y,False) for r in xvalues for y in range(-600,601) if not cubic(w,r,y)]
    roots+=[(1,r,-(a*r+c)//2,False) for r in xvalues
             if not (a*r+c)**2-(-4)*(r**3+b*r*r+e*r+f)]
    assert n+len(roots)==d
    roots+=[(0,1,1,True)]*n
    slots=[0]*(K+1)
    M=p**K
    sums=0
    for t,x,y,O in allpoints(w,d,p,K):
        depth=0
        for r,s,z,U in roots:
            if O!=U:continue
            for i in range(1,K+1):
                m=p**i
                if (not O and (x-s)%m==0 and (y-z)%m==0) or (O and t%m==0):
                    depth+=1;slots[i]+=1
                else:break
        val=t**n*prod(x-r*t*t for r in xvalues)
        assert val%p**min(K,depth)==0 and (depth>=K or val%p**(depth+1))
        sums+=depth
    assert slots[1:]==[d*p**(K-i) for i in range(1,K+1)]
    q=Q(1,p)
    exact=q**K*sums+d*q**(K+1)/(1-q)
    assert (1-q)*(1+exact)==1+(d-1)*q
    return nt
def check_level(w,p,d,K):
    h=len(affine(w,p,1))+1
    n=0
    tests=[tuple(int(k==j) for k in range(d)) for j in range(d)]
    tests+=[(0,)*d,tuple(range(1,d+1))]
    for j in range(1,K+1):
        M=p**j
        v=[basis(t,x,y,O,d,M) for t,x,y,O in allpoints(w,d,p,j)]
        assert len(v)==h*M//p
        phase=[exp(2j*pi*u/M) for u in range(M)]
        for z in tests:
            for k in range(j+1):
                Z=[a*p**k for a in z]
                R=[form(Z,P)%M for P in v]
                if k>=j:target=len(v)
                else:
                    m=p**(j-k)
                    target=p**k*sum(form(z,basis(t,x,y,O,d,m))%m==0
                        for t,x,y,O in allpoints(w,d,p,j-k))
                assert R.count(0)==target
                got=sum(sum(phase[r*a%M] for a in range(M)) for r in R)/M
                assert abs(got-target)<1.e-8
                n+=1
    return n
if __name__=='__main__':
    E=(0,0,1,-1,0);E34=(0,0,0,-34**2,0)
    regs=[(E,2,8,[0,0,1,-1]),(E,3,6,[0,1,2]),(E,5,4,[0,1,-1]),
          (E,7,3,[2,2]),(E34,3,6,[0,0,34]),(E34,5,4,[0,34,-34])]
    vals=chars=0
    for w,p,k,x in regs:
        for d in [3,4,5,6,8,9]:
            vals+=check_split(w,p,d,x[:d//2],k)
            chars+=check_level(w,p,d,min(k,{2:7,3:4,5:3,7:2}[p]))
    print(len(regs)*6,'split divisors,',vals,'point reductions,',chars,'Fourier sums')
