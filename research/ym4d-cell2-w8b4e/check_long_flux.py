"""Exact exponents, slab supports and two-half tests for LongFlux."""
from fractions import Fraction as F
from random import Random
import numpy as np
from line_lab import su,star,norm
rng=np.random.default_rng(183099)
pr=Random(864868)


def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def rates():
    n=0
    for i in range(1,201):
        nu=F(1,i)
        kap=nu/20
        eps=nu/40
        m=1-eps
        a=F(4,3)-kap
        J=i.bit_length()+2
        R=m+a
        H=m*(2-F(1,2**(J+1)))
        early=F(7,3)-nu
        need(R+H>F(13,3)-nu)
        need(early-a<1-nu/2)
        need(R<F(7,3)-kap/2)
        need(a>m and H<R)
        B=m*(1+eps/4)
        # Number of axial labels per fan path versus cost, and
        # derivative threshold in either coordinate application.
        need(B>m and B<1 and m+2*H*eps/32<B)
        n+=1
    # The same argument has no positive residual power at equality.
    need(F(7,3)-F(4,3)==1)
    need(F(7,3)+2==F(13,3))
    print(n,"strict exponent schedules and endpoint foils")


def strips():
    count=0
    for _ in range(8000):
        d=pr.randrange(5,400)
        m=pr.randrange(2,d+1)
        N=pr.randrange(1,120)
        R=N*d
        L=32*R+2*pr.randrange(1000)
        H=2*pr.randrange(1,R//2+1)
        need(H<L and L-2*m>=2*R)
        x=pr.randint(-m,R+m)
        slabs=[j for j in range(N) if j*d-m<=x<=(j+1)*d+m]
        need(len(slabs)<=4)
        # Two reflected halves with a tiny arbitrary remainder.
        M=(L//2)//d
        rem=L//2-d*M
        need(0<=rem<d and d*(M-1)+(d+rem)==L//2)
        # The last label cannot overlap the interior of two more than
        # its two neighbors, even at wrap-around.
        need(2*M>4)
        count+=1
    # Thickening every strip by its full macroscopic length would
    # spoil bounded incidence.
    d=4
    N=100
    x=2*d
    need(sum(j*d-N*d<=x<=(j+1)*d+N*d for j in range(N))==100)
    print(count,"slab and label checks; global-thickening failure")


def conditioned():
    tests=0
    for n in (1,2,3,4,5,10,100):
        for _ in range(40):
            weights=rng.random(n)
            weights/=sum(weights)
            q=rng.normal(size=(n,4))
            q/=np.linalg.norm(q,axis=1)[:,None]
            X=su(q)
            scalar=(X[:,None]@star(X[None,:]))[:,:,0,0].real
            need(np.max(abs(scalar-q@q.T))<1.e-10)
            E=weights@(scalar**2)@weights
            M=q.T@(q*weights[:,None])
            need(abs(E-np.trace(M@M))<1.e-10 and E>=.25-1.e-10)
            tests+=1
    # Distinct endpoint rules in two halves can give zero correlation
    # even when each half has exactly unit length.
    Q=su(np.eye(4))
    need(max(abs((a@star(b))[0,0].real) for a in Q[:2] for b in Q[2:])<1.e-10)
    # A matching distribution on orthogonal quaternions attains 1/4.
    need(np.mean(((Q[:,None]@star(Q[None,:]))[:,:,0,0].real)**2)==.25)
    print(tests,"conditional moment checks, unequal-half foil and sharp 1/4")


if __name__=="__main__":
    rates()
    strips()
    conditioned()
