"""Exact band incidences, split locations and the support-pivot bound."""
from collections import Counter
from itertools import product,combinations
from math import log2,prod,sqrt
from fractions import Fraction as F
from random import Random
from check_fan import width,probabilities


def need(v,*msg):
    if not v:
        raise ArithmeticError(msg)


def incidence(N,r,s):
    # Counts divided by r at the end. Record a band if it contains
    # a vertex of a vertical run of strictly positive length.
    W=width(N)
    turn,band=Counter(),Counter()
    def add(col,a,b,cost):
        if a==b:
            return
        for i in range(a,b):
            turn[col,i]+=cost
        for t in range(a//s,b//s+1):
            band[col,t]+=cost
    for y in range(r):
        if N==1:
            add(0,0,y,1)
            add(1,0,y,1)
        else:
            add(0,0,y//W,1)
            add(N,0,y//W,1)
            t=1
            while t<W:
                a=t*y//W
                b=2*t*y//W
                for col in range(t,2*t):
                    add(col,a,b,F(1,t))
                    add(N-col,a,b,F(1,t))
                t*=2
    B=sum(F(v,r)**2 for v in band.values())
    K=sum(F(v,r)**2 for v in turn.values())
    need(B<=20*(1+log2(N))*(1+F(r,s*N)),N,r,s,B)
    return B,K


def loads():
    trials=0
    for N in (*range(1,13),16,23,24,32,35,64):
        for s in (2,4,8,16):
            for r in sorted({1,2,3,s,N,s+1,N//2+1,N+1,2*N+1}):
                B,K=incidence(N,r,s)
                a,k=probabilities(N,r)
                need(K==k)
                m=s*s
                if r<=N*s*sqrt(s):
                    need(a+B/m<=90*(1+log2(N))*N/r)
                trials+=1
    # The required s gain on long turns fails on short ones if the
    # additive 1 in the band count is omitted.
    B,K=incidence(2,2,64)
    need(B>K/64*50)
    # At the limiting aspect ratio, reversing the roles of the two
    # weights makes the single long move too expensive.
    N,r,s=1,64,16
    B,K=incidence(N,r,s)
    need(K/s**2>5/r and B/s**2<2/r)
    print(trials,"band loads, short-band and no-coarsening foils passed")


def subdivide(start,end,s):
    positions=[start]+list(range((start//s+1)*s,end,s))+[end]
    return list(zip(positions,positions[1:]))


def partitions():
    rng=Random(18394)
    count=0
    for _ in range(1000):
        s=2**rng.randrange(1,9)
        a=rng.randrange(0,s**2)
        b=rng.randrange(a+1,a+1+s*120)
        blocks=subdivide(a,b,s)
        need(sum(y-x for x,y in blocks)==b-a)
        need(sum(y-x<s for x,y in blocks)<=2)
        for x,y in blocks:
            need(x//s==(y-1)//s and y//s<=1+x//s)
            count+=1
        # Large intervals between endpoints at multiples of s are
        # compared via dyadic joins; their errors add in norm.
        H=s*len(blocks)
        n=1
        price=0.
        while n<s:
            price+=sqrt(H/(2*n))*sqrt(n)
            n*=2
        need(price<=sqrt(H)*log2(s))
    print(count,"aligned subdivisions and dyadic joins passed")


def pivots():
    # Enumerate all exact supports in two bands with three layers each.
    # Split each vector on a support by one active long layer per band
    # (or by the short label). The triangle sum must follow the split.
    rng=Random(720)
    layers=tuple(range(6))
    paths=[tuple(i for i in layers if rng.getrandbits(1)) for j in range(19)]
    trials=0
    for m in range(1,len(layers)+1):
        for support in combinations(layers,m):
            bands=set(i//3 for i in support)
            groups=Counter()
            values=[]
            for path in paths:
                val=rng.uniform(-1.,1.)
                tag=tuple(min([i for i in support if i in path and i//3==u],default=-1)
                          for u in sorted(bands))
                groups[tag]+=val
                values.append(val)
            possible=prod(1+sum(i//3==u for i in support) for u in bands)
            need(len(groups)<=possible<=2**len(support))
            need(sum(values)**2<=2**len(support)*sum(v**2 for v in groups.values())+1.e-12)
            trials+=1
    # If one simply groups heights without recording a pivot, averaging
    # a single uniformly located derivative loses a factor band width.
    s=64
    A=sum((1/s)**2 for _ in range(s))
    need(1/A==s)
    print(trials,"exact label splits, discarded-pivot price",1/A)


def schedules():
    for s in (16,128,2048,2**20):
        m=s*s
        N=m
        r=int(m**(7/4))
        # n vertical bands for one path and its pointwise majorant,
        # distinguished from the improved expectation.
        need((r/s)/m**1.5<.5)
        need(abs((r/s)/(m*N)/(N/r)-1.)<.001)
        # Larger aspect ratio costs a full square-root power.
        r=m**2
        need((r/s)/(m*N)/(N/r)==s)
    print("aspect constraints and overextension foil passed")


if __name__=="__main__":
    loads()
    partitions()
    pivots()
    schedules()
