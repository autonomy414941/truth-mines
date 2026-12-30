"""Small torus parity and complex-analysis diagnostics for Fisher counts."""
from cmath import exp as cexp,phase
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import pi,log,sin,sqrt
from random import Random
import mpmath as mp

def require(x,*data):
    if not x:
        raise ArithmeticError(data)

def surfaces():
    # All four-dimensional side-two plaquettes. Oriented link ids are
    # distinct even on side 2. For each odd seam intersection enumerate
    # all subsets of size at most four in GF(2), with no duplicates.
    pla=[]
    for x in range(16):
        for i,j in combinations(range(4),2):
            edges=[(x,i),(x^(1<<i),j),(x^(1<<j),i),(x,j)]
            mask=sum(1<<(4*y+d) for y,d in edges)
            odd=(i,j)==(0,1) and x%4==0
            pla.append((mask,odd,x,i,j))
    require(len(set(p[0] for p in pla))==96)
    counts=Counter()
    pos=[p for p in pla if p[1]]
    neg=[p for p in pla if not p[1]]
    for m in range(1,5):
        for j in range(1,m+1,2):
            for P in combinations(pos,j):
                for Q0 in combinations(neg,m-j):
                    z=0
                    for p in P+Q0:
                        z ^= p[0]
                    if z:
                        continue
                    counts[m]+=1
                    require(m==4 and set(p[3:] for p in P+Q0)=={(0,1)})
                    require(len({p[2]//4 for p in P+Q0})==1)
    require(counts=={4:4},counts)
    # High-temperature deletion recursion. e^x-1 <= x/(1-x).
    delta=Q(1,199)
    a=delta*Q(50,49)**21
    require(80*a<1 and a/(1-80*a)<Q(1,50))
    require(2**1000>1600**93)
    print("side-two seam parity and polymer disk passed",dict(counts))

def potential():
    rng=Random(16003)
    r1,r2=.78,.92
    tests=0
    for N in (1,2,7,16,64):
        for _ in range(5):
            poles=[rng.uniform(.02,.99)*cexp(2j*pi*rng.random()) for _ in range(N)]
            # A near-real pole defeats evaluation at a prespecified endpoint.
            poles[0]=complex(r2,1e-30)
            cost=lambda x:sum(log(2/abs(x-a)) for a in poles)
            r=min([r1+(r2-r1)*(j+.5)/1024 for j in range(1024)],key=cost)
            require(cost(r)<=N*(1+log(4/(r2-r1))))
            if N==1:
                require(cost(r2)>10*cost(r))
            def penalty(w):
                v=0
                for a in poles:
                    for u,b in ((w,a),(w-r,a-r)):
                        v-=log(max(1e-200,abs(sin(phase(u)-phase(b)))))
                return v
            w=min((r*sqrt(rng.random())*cexp(2j*pi*rng.random())
                   for j in range(128)),key=penalty)
            require(penalty(w)<=5*N*log(2))
            for j in range(1,33):
                for u in (w*j/32,r+(w-r)*j/32):
                    prod=sum(log(abs((1-a.conjugate()*u)/(u-a))) for a in poles)
                    p=N+3
                    lhs=p*log(abs(u)/r)+prod
                    rhs=5*N*log(2)+max(cost(r),N*log(2/r))
                    require(lhs<=rhs+1e-11)
                    tests+=1
    print(tests,"two-leg Blaschke costs passed, near-real endpoint rejected")

def cancellation():
    # Include both a common zero and a large unmatched multiplicity.
    mp.mp.dps=100
    for n in (4,16,64):
        for M in (1,2,148):
            a=mp.mpf('.67')*mp.exp(1j*mp.pi/n)
            zero=mp.mpf('.24')*1j
            def pair(z,m):
                return (1+(z/mp.mpf('.67'))**n)**m*(1+(z/mp.mpf('.24'))**2)**31
            def logd(z):
                return mp.diff(lambda w:pair(w,2*M),z)/pair(z,2*M)-mp.diff(lambda w:pair(w,M),z)/pair(z,M)
            dz=mp.mpf('1e-30')
            # Differentiate the short product exactly to avoid evaluating
            # tiny powers by a finite-difference rule at a multiple root.
            def exact(z,m):
                return m*n*z**(n-1)/(mp.mpf('.67')**n+z**n)+62*z/(mp.mpf('.24')**2+z**2)
            z=mp.mpc('.31','.12')
            require(abs(logd(z)-exact(z,2*M)+exact(z,M))<mp.mpf('1e-85'))
            z=zero+dz
            require(abs(dz*(exact(z,2*M)-exact(z,M)))<mp.mpf('1e-24'))
            z=a+dz
            require(abs(dz*(exact(z,2*M)-exact(z,M))-M)<mp.mpf('1e-24'))
    print("common zeros and multiplicities through 296 passed")

def cones():
    mp.mp.dps=120
    for theta in (pi/6+.03,pi/5,pi/4,pi/3,pi/2-.03):
        k=pi/(2*theta)
        def chi(z):
            u=(1+z)**k
            return (u-1)/(u+1)
        def inv(w):
            return ((1+w)/(1-w))**(1/k)-1
        for x in (.01,.5,1,8,27):
            for y in (-1,0,1):
                z=-1+x*cexp(.97j*y*theta)
                w=chi(z)
                require(abs(w)<1 and abs(inv(w)-z)<1.e-9)
        for b in (10,100,10000,1000000):
            r=chi(mp.mpf(2*b))
            ratio=mp.log(1/r)*(1+mp.mpf(2*b))**k
            require(2<ratio<2+mp.mpf(2)/(3*((1+mp.mpf(2*b))**(2*k)-1)),ratio)
    # A power-law contradiction needs strict inequality on the exponent.
    for k in (2.7,3.,3.25):
        t=mp.mpf('1e800')
        q=t**(3-mp.mpf(k))/mp.log(t)**2
        require((q>1)==(k<3))
    # Critical log-corrected opening. The image of Re v > 0 uses a
    # logarithm with positive real part and converges to the predicted angle.
    for lam in (.51,2/3,.7,1.25):
        for logy in (1e2,1e3,1e4,1e5):
            y=mp.exp(logy)
            def f(v):
                t=mp.log(1+v)
                return mp.exp(t/3)*(1+t/9)**lam
            z=f(1j*y)-f(1)
            rate=(mp.arg(z)-mp.pi/6)*6*mp.log(abs(z))/mp.pi
            require(abs(rate-lam)<(40+20*lam**2)*mp.log(logy)/logy)
            b=f(y)-f(1)
            ratio=mp.log((y+1)/(y-1)) if logy<120 else 2/y
            c=ratio*b**3/mp.log(b)**(3*lam)
            require(abs(c/(2/3**(3*lam))-1)<80*mp.log(logy)/logy)
    print("shifted cone, log opening and limiting power checks passed")

if __name__=="__main__":
    surfaces()
    cancellation()
    potential()
    cones()
    print("POLE_CHECKS_OK")
