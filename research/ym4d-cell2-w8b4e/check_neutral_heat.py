"""Reproducible checks for NeutralHeat.md.

All final scalar margins are rational comparisons. The Markov and
quaternion checks use floating point, with strict regression tests.
"""
from math import isqrt
from fractions import Fraction as F
import numpy as np


def need(x,*message):
    if not x:
        raise ArithmeticError(message)


def root(x,up=False):
    x=F(x)
    n=10**12
    u=isqrt(x.numerator*n*n//x.denominator)
    v=F(u+int(up),n)
    need(v*v>=x if up else v*v<=x)
    return v


def upper_power(q,decimal):
    # Exact test for 2^{-q}<decimal via integers.
    q=F(q)
    x=F(decimal)
    need(q>0 and x>0 and 2**q.numerator*x.numerator**q.denominator>x.denominator**q.denominator)
    return x


def margin(costs):
    costs=list(map(F,costs))
    A=sum(costs)
    n=len(costs)
    m=root(1-max(costs))
    lo=m-root(A*F(n-1,n),True)
    need(lo>0)
    return lo*lo,A


def budgets():
    for costs in [[".09"]*3,[".06"]*4,[".075",".075",".11"]]:
        m,a=margin(costs)
        print("lower norm squared, upper deficit",costs,float(m),float(a))
        need(m>a)
    m,a=margin([".06",".06"])
    need(m>4*a)
    print("two-factor Rayleigh ratio below",float(a/m))
    m1,a1=margin([".1"]*3)
    m2,a2=margin([".07"]*4)
    need(m1<a1 and m2<a2)
    # For n=L/2, t=ceil(L/96) and R0(t)<=1.5, these bound limsup
    # contributions. A nontrivial shift on a simple leading line
    # is charged once, irrespective of how many axes see it.
    other=F(1,2)**48 + 7*F(3,2)*upper_power(F(47,4),".000291")
    need(other<F(".00306"))
    P={z:upper_power(48*F(z),s) for z,s in
       [(".06",".13585"),(".075",".08247"),(".09",".05007"),(".11",".02574")]}
    A=other+3*P[".09"]+P[".075"]
    B=other+P[".06"]+3*P[".11"]
    need(max(A,B)<F(".236"))
    for i,v in enumerate([A,B]):
        print("shift budget",i+1,str(v),"=",float(v))
    # Treating the two leading deficits independently would miss this.
    need(other+P[".06"]+3*P[".09"]>F(1,4))
    need(F(1,4)-max(A,B)>F(".014"))
    # Even a cap on the neutral trace does not suppress a charged band.
    tiny=F(1,2)**96
    need(1/(2*(1+tiny))>F(1,2)-F(1,2)**97)
    print("verified the 1/4, .236, .014 and 2^-97 margins")


def radial():
    rng=np.random.default_rng(123331)
    a=rng.normal(size=20000)+1j*rng.normal(size=20000)
    b=rng.normal(size=20000)+1j*rng.normal(size=20000)
    a[:100]=0
    def double(z):
        return np.divide(z*z,abs(z),out=np.zeros_like(z),where=abs(z)>0)
    cost=4*abs(a-b)**2-3*(abs(a)-abs(b))**2
    need(np.min(cost-abs(double(a)-double(b))**2)>-1.e-11)
    for n in [12,32,128,1024,4096]:
        # Lazy nearest-neighbor walk on the n-cycle. Translation by n/2
        # is the center involution. sine and cosine give two leading odd modes.
        x=2*np.pi*np.arange(n)/n
        v=np.exp(1j*x)
        need(np.max(abs(v+np.roll(v,n//2)))<1.e-12)
        def energy(w):
            return np.mean(abs(w-np.roll(w,1))**2)/4
        ratio=energy(v)/energy(double(v))
        need(ratio>=.25)
        print(n,"odd to neutral deficit ratio",round(float(ratio),10))
    need(ratio<.250001)
    # A positive two-state chain alone does not fix the translation sign
    # of an isolated electric level.
    P=np.array([[.99,.01],[.01,.99]])
    flip=np.array([[0.,1.],[1.,0.]])
    odd=(np.eye(2)-flip)/2
    need(np.trace(odd@P@flip)<0)


def product_sign():
    rng=np.random.default_rng(530857)
    for k in (2,3,4,8):
        a,b=rng.normal(size=(2,5000,k))
        a[::20,0]=0
        def signed(q):
            return np.prod(np.sign(q),axis=1)*np.min(abs(q),axis=1)
        need(np.all((signed(a)-signed(b))**2<=np.sum((a-b)**2,axis=1)+1.e-13))
        s=rng.choice([-1.,1.],size=(1,k))
        need(np.all(signed(s*a)==s.prod()*signed(a)))
    # Ordinary multiplication cannot have this global Lipschitz price.
    a,b=np.array([10.,1.]),np.array([10.,2.])
    need((a.prod()-b.prod())**2>50*np.sum((a-b)**2))
    # Check coverage of the minimum-over-proper-subsets cases
    # (the three spatial axes are interchangeable).
    count=0
    A=np.array([0,.059,.06,.061,.074,.075,.089,.09,.109,.11,.24,.25,.4])
    for p in A:
        for q in A:
            for r in A:
                # If the pair leader is not a strict minimum, p<=q.
                maybe_pair=q<.25 and p<=q and max(p,q)>=.09
                maybe_pair &= not (p<.075 and q<.11)
                # If triple nonstrict, either single or pair has no higher cost.
                maybe_triple=r<.25 and min(p,q)<=r and r>=.06
                if maybe_triple and r<.075 and maybe_pair:
                    need(q>=.11)
                count+=1
    print(count,"symmetric charge orderings, signed minima and product foil")


if __name__=="__main__":
    radial()
    product_sign()
    budgets()
