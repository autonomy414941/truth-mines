"""Horizontal strip propagation and normalized cube comparisons.

No lattice partition data is used. This checks the finite scalar
convexity and conformal estimates including cases close to poles.
"""
from math import log, log1p, exp, pi, sin, tan, cos
from cmath import phase
from random import Random
import mpmath as mp
from check_moving import need

rng=Random(299412)


def relative_log(v):
    a=abs(v)
    return max(0.,-log(a))


def run_path():
    # A disk path has three parts. Use the weight at its final scale
    # everywhere, including poles well behind or to the side.
    eta=.007
    rho=.04
    cases=0
    worst=[0.,0.,0.]
    averted=0
    for delta in [.25,.03125,.0001,1.e-8,1.e-12]:
        for _ in range(650):
            th=rng.uniform(-eta,eta)
            v=tan(th)
            y=rng.uniform(.5,1.)
            s=delta*y
            # Variables measured from 1 for near-real precision.
            t=s**rng.random()
            if _%3==0:
                d=(delta/8)*(16/delta)**rng.random()
                aa=d*complex(cos(rng.uniform(-1.4,1.4)),rng.uniform(-1,1))
            elif _%3==1:
                t0=(delta/2)*(2/delta)**rng.random()
                aa=t0*complex(1,-v+rng.choice([-1,1])*10**rng.uniform(-10,0))
            else:
                aa=s*complex(1+rng.choice([-1,1])*10**rng.uniform(-11,0),rng.uniform(-eta,eta))
            beta=2*aa.real-abs(aa)**2
            if not rho<=abs(1-aa)<=1-delta/8 or beta<=0:
                continue
            k=beta/(delta+abs(aa))**2
            c=1+relative_log(sin(th+phase(aa)))
            q=1+relative_log((aa.real-s)/delta)
            for ip,uu,bound in [
                (0,complex(1,-rng.random()*v),k),
                (1,t*complex(1,-v),k*t*c),
                (2,s*complex(1,-rng.random()*v),k*delta*q)]:
                dist=abs(aa-uu)
                val=log1p((2*uu.real-abs(uu)**2)*beta/dist**2)/2
                # Verify exactly which bound pays for a near-hit.
                ratio=val/bound
                worst[ip]=max(worst[ip],ratio)
                need(ratio<10000 if ip==0 else ratio<100)
                if ip==2 and q>15:
                    averted+=1
                cases+=1
    need(averted>300)
    # A uniform O(delta) price per point is false near the endpoint.
    d=1.e-10
    a=d+1.e-4j*d
    g=log1p((2*d-d*d)*(2*a.real-abs(a)**2)/abs(a-d)**2)/2
    need(g>9 and d*(2*a.real-abs(a)**2)/(d+abs(a))**2>.45)
    # An endpoint value can still cost an arbitrarily large factor
    # compared with the weight delta*k if one omits endpoint averaging.
    need(g>15*d*(2*a.real-abs(a)**2)/(d+abs(a))**2)
    print(cases,"weighted pole comparisons",worst,"near hits",averted)


def chart_checks():
    mp.mp.dps=70
    samples=0
    for slope in [mp.mpf('.15'),mp.mpf('2.7'),mp.mpf(110)]:
        eps=mp.mpf('.00005')
        A=mp.mpf('500000')
        def f(s):
            return eps*s+(slope-eps)*mp.log1p(mp.exp(s-A))
        b=f(mp.log(2))
        for t in map(mp.mpf,[.1,1,50,1.e4,1.e5,4.e5,5.e5,6.e5,1.e7]):
            for y in [-.999999,-.6,0,.6,.999999]:
                s=mp.mpc(t,y*mp.acos(mp.exp(-t)))
                z=f(s)-b
                der=eps+(slope-eps)/(1+mp.exp(A-s))
                need(der.real>0 and abs(z.imag)<slope*mp.pi/2)
                need(z.real>=-b and z.real<=f(t)-b+mp.mpf('1e-55'))
                if z.real<=6:
                    need(abs(z.imag)<mp.mpf('.0001'))
                if t>=A+300:
                    need(abs(z-(s*slope-(slope-eps)*A-b))<mp.mpf('1e-54'))
                samples+=1
        # eta = A0/slope in the count exponent; increasing the width
        # corresponds to reducing eta, without changing slope A0 in B.
        B=slope*mp.mpf('1e7')
        t=(B+(slope-eps)*A+b)/slope
        need(abs(f(t)-b-B)<mp.mpf('1e-50'))
        need(abs(f(t+mp.log(8))-f(t)-slope*mp.log(8))<mp.mpf('1e-50'))
        # A straight strip chart reaching its asymptotic height
        # immediately cannot fit this arbitrarily thin passage.
        need(mp.im(slope*mp.mpc(mp.log(2),.2))>mp.mpf('.0001'))
    print(samples,"chart samples with a narrow passage and finite cap")


def direction():
    # Transfer eigenvalues 1 and exp(-d), allowing multiplicities.
    # log sum of powers divided by the exponent is convex in time.
    tests=0
    for m in [1,2,100,10**5]:
        for L in [4,5,6,11,100,521]:
            for z in [.001,.3,2.,6.,10.,50.]:
                def p(s):
                    return log1p(m*exp(-z*s/L))/s
                for r in [L+1,L+2,2*L-1,2*L,3*L,1000*L]:
                    frac=min(1,(r-L)/L)
                    need(p(L)>p(r) and p(L)-p(r)>=frac*(p(L)-p(2*L))-1.e-15*p(L))
                    tests+=1
    # Separate convexity need not yield a linear price for
    # simultaneous variation. This monotone multi-affine pressure
    # attains the fourth power from iterating the chord inequalities.
    from fractions import Fraction as F
    from itertools import product
    from math import prod
    for L in [4,25,111,500]:
        for h in [1,L//2,L-1,L]:
            s=F(h,L)
            def pressure(v):
                return 2-prod(v)
            both=pressure([s]*4)
            weights=sum(s**sum(x)*(1-s)**(4-sum(x))*pressure(x)
                        for x in product([0,1],repeat=4))
            need(2-both==s**4 and weights==both)
            if h<L:
                need(2-both<s)
    # A normalized multiplicity difference can survive at a zero
    # common to both partitions, even if the raw multiplicities agree.
    for L,M in [(4,5),(6,9),(7,18)]:
        for a,b in [(1,1),(L**4,M**4),(2*L**4,2*M**4)]:
            need((a*M**4==b*L**4)==(a!=1))
    # A lower bound on all pair sums need not imply a uniform
    # individual power. At sparse exceptional indices j use only the
    # preceding exceptional index to set the count.
    bad={3:1}
    for _ in range(3):
        j=max(bad)
        bad[j**10]=j
    def size(i):
        return bad.get(i,i)
    for l in bad:
        if l>3:
            need(size(l)**10==l)
        for r in sorted({l-1,l+1,*bad}):
            if l!=r:
                need(max(size(l),size(r))>=min(l,r))
    print(tests,"pressure comparisons, multi-affine, multiplicity and sparse exception foils")


def model():
    # Entire positive-coefficient polynomial on the real ray. Its
    # logarithm starts at order L, reaches log 2 by B=A log L
    # and grows at most linearly (coarse envelope with factor L).
    # A log of size o(1) at any fixed B is fully consistent.
    for L in [64,512,8192,65536]:
        A=1.2
        B=A*log(L)
        need(L*log(1/B)<-L)
        need(log1p((B/B)**L)==log(2))
        # Disk example (1+u^L) has no interior zeros, and at
        # delta << 1/L reaches a constant anyway.
        need(log1p((1-1/L**2)**L)>.6)
    print("boundary-scale and fixed-compact counterexamples")


if __name__=="__main__":
    run_path()
    chart_checks()
    direction()
    model()
