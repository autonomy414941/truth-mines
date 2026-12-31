"""Exact determinant, zero-mode, and interval tests for uniform_torons.md."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import isqrt,prod

# Formal exponent counts, including the three types of stabilizers.
def dimensions():
    for p in (2,4,6,8,16,72):
        for n in (p,p//2):
            V=p**3*n
            for stab,harm,angle,trans in ((3,12,0,9*V-9),(1,4,4,9*V-3),(0,0,0,9*V)):
                assert (3*V-stab)+harm+trans==12*V
                assert trans+(harm-angle)==12*V-((3*V-stab)+angle)
            assert F(V**2,p**3*n)==V # angular product
            # z powers in the central and regular pieces
            assert F(9,2)-3==F(3,2)
            # Gauge stabilizer, quartic rescaling, and the three primed determinants
            assert F(V**3,p**12)==F(n,p)**3
            # Temporal zero mode plus the angle volume in the half-cube comparison.
            assert F(p**6,8)*F(16,p**2)**3==512
    # Strip all pi powers; log-radius coefficient of J in units of pi^6.
    assert F(16,8*4)==F(1,2)
    # For V=1 the Wilson leading term in units pi^(-2) is 1/8.
    assert F(16,2**4)*F(1,8)==F(1,8)

def ring(n, phase, x):
    # Determinant at scalar spatial eigenvalue x, via recurrence
    # u_j=y^j+y^-j with y+y^-1=2+x.
    a,b=2,2+x
    for _ in range(n):
        a,b=b,(2+x)*b-a
    return a-2*phase

def det_periods():
    for n in (2,3,4,6,8,10,24):
        for x in [F(0),F(1,5),F(13,6),F(10)]:
            assert ring(2*n,1,x)==ring(n,1,x)*ring(n,-1,x)
            assert ring(n,-1,x)-ring(n,1,x)==4
        # First derivative at zero of the same recursion.
        a,b=0,1
        for _ in range(n):
            a,b=b,2*b+2-a
        assert a==n*n
    # Without the omitted zero-mode determinant the periodic product
    # vanishes, and deleting the entire spatial zero sector misses p^6
    # in the three-character numerator.
    for p in range(2,24):
        assert ring(p,1,0)==0 and ring(p,-1,0)==4
        assert F(p*p,ring(p,-1,0))**3 * 64 == p**6
    # Scalar mesh products at p=4, using Q(sqrt(2)).
    def mul(x,y):
        a,b=x
        c,d=y
        return (a*c+2*b*d,a*d+b*c)
    def mesh(axes):
        val=(1,0)
        for idx in product(range(4),repeat=4):
            a=b=0
            for i,j in enumerate(idx):
                if i in axes:
                    a+=2
                    b+=(-1,1,1,-1)[j]
                else:
                    a+=(0,2,4,2)[j]
            if a or b:
                val=mul(val,(a,b))
        assert not val[1] and val[0]>0
        return val[0]
    direct=mesh(())
    antitime=mesh((3,))
    antispace=mesh((0,))
    both=mesh((0,3))
    assert antitime==antispace
    h=[0,2,4,2]
    hs=[sum(a) for a in product(h,repeat=3)]
    assert direct==16*prod(ring(4,1,x) for x in hs if x)
    assert antitime==prod(ring(4,-1,x) for x in hs)
    assert both>antitime>direct//16
    # A single mix of signs changes the product, so they cannot all be periodic.
    assert direct**3!=antitime*antispace*both

# Rational enclosures with outward dyadic rounding.
S=2**98
def down(a):
    return F((a*S).__floor__(),S)
def up(a):
    return F((a*S).__ceil__(),S)
def root(a):
    lo=F(isqrt(int(a*S*S)),S)
    return lo,lo+F(1,S)
def atan(x):
    t=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
    return t,t+x**65/65
a,b=atan(F(1,5))
c,d=atan(F(1,239))
# Machin, 4 atan(1/5) - atan(1/239) = pi/4.
PL,PU=down(16*a-4*d),up(16*b-4*c)
assert 3<PL<PU<4

def exp_neg(lo,hi):
    assert 0<=lo<=hi<=256
    def part(x):
        z=-x/256
        t=F(1)
        for k in range(26,0,-1):
            t=1+t*z/k
        return t
    l,u=down(part(hi)-F(1,10**27)),up(part(lo))
    # 1/27! < 10^-27 is a safe bound on the next alternating term.
    for _ in range(8):
        l,u=down(l*l),up(u*u)
    return l,u

def log_coth(lo,hi):
    # x = exp(-2v), log coth(v)=log((1+x)/(1-x)).
    l,u=exp_neg(lo,hi)
    assert 0<=l<=u<F(1,20)
    def part(x):
        return 2*sum(x**(2*i+1)/(2*i+1) for i in range(12))
    return down(part(l)),up(part(u)+2*u**25/(25*(1-u*u)))

def sums(offset,rate):
    N=32
    coords=[range(-N+offset,N+1,2),range(-N,N+1,2),range(-N,N+1,2)]
    counts=Counter(x*x+y*y+z*z for x,y,z in product(*coords))
    left=right=F(0)
    for n,m in counts.items():
        if not n:
            continue
        l,u=root(F(n,4))
        lo,hi=log_coth(rate*PL*l,rate*PU*u)
        left+=lo*m
        right+=hi*m
    # Tail in integer coordinates twice the spatial vector. exp(-pi/2)<1/4,
    # each summand <=4*4^-j, shell size <=24*j^2+2 and tail ratio <=1/3.
    assert sum(F(3,2)**j/[1,1,2,6][j] for j in range(4))>4
    j=N+1
    right+=F(3,2)*4*(24*j*j+2)*F(1,4)**j
    return left,right

def bounds():
    x,y=sums(0,1)
    r,t=sums(0,2)
    f,g=sums(1,2)
    l,u=exp_neg(6*r+2*f,6*t+2*g)
    lo,hi=l*root(PL/2)[0],u*root(PU/2)[1]
    def show(name,l,r):
        base=10**12
        left=(l*base).__floor__()
        right=(r*base).__ceil__()
        assert right-left<=2
        print(name,left,right,"in 1e-12 units")
    show("Maxwell",6*x,6*y)
    show("twist ratio coefficient",lo,hi)
    assert F(582978959,10**8)<6*x<6*y<F(582978960,10**8)
    assert F(73407,10**5)<lo<hi<F(73409,10**5)

if __name__=="__main__":
    dimensions()
    det_periods()
    bounds()
    print("OK: orbit counts, quartic factor, periodic and antiperiodic products, infinite-sum bounds")
