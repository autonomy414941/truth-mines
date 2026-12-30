"""Positive Laplace strip over a Wilson tail.  Exact rational checks, Python 3."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial

def exp_lo(x):
    return sum(x**j/factorial(j) for j in range(40))
def exp_hi(x):
    assert 0 <= x <= 10
    return exp_lo(x)+2*x**40/factorial(40)

def atan(t,n):
    return sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(n))
pi0,pi1=Q('3.14159'),Q('3.14160')
assert pi0<16*atan(Q(1,5),12)-4*atan(Q(1,239),13)
assert pi1>16*atan(Q(1,5),13)-4*atan(Q(1,239),12)
eps=Q('.00145')
assert eps*exp_lo(25*pi0/12)>1
m,jump=Q('.4971'),Q('.992')
assert m==Q(1,2)-2*eps and 1-5*pi1/3*eps>jump
# Lower bound to circle mean at 10 by power series.
s=sum(Q(25**k,factorial(k)**2) for k in range(30))
t=sum(Q(5*25**k,factorial(k)*factorial(k+1)) for k in range(30))
assert t>Q('.948')*(s+2*Q(25**30,factorial(30)**2))
assert Q('.04')*10>Q('.52')**2
# Pair the parity classes and check every plaquette in every period.
a={}
for i,k in [(0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)]:
    assert (i^k).bit_count()==1
    a[i]=a[k]=(i^k).bit_length()-1
for x,y in combinations(range(4),2):
    for v in range(16):
        assert sum((a[v]==x,a[v]==y,a[v^1<<x]==y,a[v^1<<y]==x))==1
# Check all boundary patterns through period 7, both parities and in 5D.
for D,n in product((4,5),range(4,8)):
    def sel(v,k):
        if D==5 and (v[4]%2 or v[4]>=n-1): return 0
        if n%2 and n-1 in v[:4]: return 0
        return int(k==a[sum((i%2)<<j for j,i in enumerate(v[:4]))])
    count=0
    for v in product(range(n),repeat=D):
        count+=sum(sel(v,k) for k in range(D))
        nbr=[v[:k]+((v[k]+1)%n,)+v[k+1:] for k in range(D)]
        for x,y in combinations(range(D),2):
            assert sel(v,x)+sel(v,y)+sel(nbr[x],y)+sel(nbr[y],x)<=1
    assert count==(n-n%2)**4*(n//2 if D==5 else 1)
# Lower variance envelope for the tilted sphere S^3.
r0=Q('1.45')/60
assert 4*Q('.08')*exp_hi(Q(9,8))<1
assert r0**2<4*Q('.08')*Q('.002')
u=Q(9,4)
assert 4*r0*exp_hi(u+u*u/8)<u
for u in [Q(9,4),Q(60)]:
    assert Q(3,2)-Q(21,8)/u-Q(9,16)/u/(u-Q(3,4)) > r0*u
assert Q('.02')**2*2*Q(3*5*7*9,16)/24<Q('.002')
def cap(X,r,D,q,f):
    X,r=map(Q,(X,r))
    d=2*D-2
    A=D*(D-1)//2
    a=X-5*r
    assert X>=100*r and a>=10
    if q:
        g=A*(Q(3,2)/a-Q(3,8)/a**2)
        c=Q('.723')*f-Q('.725')/d*Q(3,2)*A/(X-Q('.725')*Q('.02')**2/d)
        c=max(0,c)
    else:
        g=A*Q('.52')/a
        c=0
    return r/(pi0*m)*(g-2*jump*c/X),c
def upper(q):
    return ("%d.%09d"%divmod(-(-q*10**9//1),10**9))
for X,r in [(11,'.1'),('18.5','.1'),('64.4','.644'),(2500,'.1'),(6000,'.1')]:
    print(X,r)
    for D,q,lab in [(4,0,'4 U1'),(5,1,'5 SU2'),(4,1,'4 SU2')]:
        f=Q(319,320)**4*(Q(319,640) if D==5 else 1)
        out=[cap(X,r,D,q,t)[0] for t in [0,f,1 if D==4 else Q(1,2)]]
        print(lab,*map(upper,out))
assert cap(11,'.1',4,1,0)[0]<Q('.054')
assert cap(11,'.1',4,1,Q(319,320)**4)[0]<Q('.047')
print('tail strip checks passed')
