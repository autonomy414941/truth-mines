"""Tests for iteration of the vertical block estimate. Numerical models
are synthetic. Identities with exponents and incidences use integers.
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations
from math import sqrt,prod
from random import Random
import numpy as np
from line_lab import su,star,norm
from check_grouped_chain import polar,random_near

rng=np.random.default_rng(702136)
prng=Random(717498)


def need(x,*args):
    if not x:
        raise ArithmeticError(args)


def near(x,y,tol=1.e-10):
    need(np.max(abs(x-y))<tol,np.max(abs(x-y)))


def exponents():
    count=0
    for J in range(1,13):
        m=1<<(2**(J+1))
        d=[1<<(2**(J+1)-2**(J+1-j)) for j in range(J+2)]
        need(d[0]==1 and d[1]**2==m)
        for j in range(1,J+1):
            M=d[j]//d[j-1]
            need(d[j]**2==m*d[j-1])
            need(d[j+1]**2==m*d[j])
            need((d[j+1]//d[j])**2==M)
            need(d[j]//d[j-1]==M and M*d[j-1]==d[j])
            count+=1
            # A single parent mean gives an average of N=M sums
            # with M terms each, divided by N^2 in squared cost.
            need(F(M*M,M**2)==1)
            need(F(M*(M-1),(M-1)**2)>1)
        H=m*d[J+1]
        need(H*H==m**3*d[J])
        need(F((m*m*H).bit_length()-1,m.bit_length()-1)==4-F(1,2**(J+1)))
        # Prematurely putting H=m^2 would lose the residual ratio.
        need(F(m**4,m**3*d[J])==m//d[J]>1)
    print(count,"scale and width identities; heights approach exponent two")


def split(a,n,d):
    return [(i,min(d,a+n-i)) for i in range(a,a+n,d)]


def word(a):
    out=np.eye(2)
    for x in a:
        out=out@x
    return out


def joins(V,z,steps):
    # V[level-zero plate, time] is the elementary transport with
    # the local plate corner chosen independently of its parent.
    # z[j][a,t] transports child a at height t to its parent.
    data=[{(a,t,1):V[a,t] for a in range(len(V)) for t in range(V.shape[1])}]
    L=V.shape[1]
    for j,(lift,n) in enumerate(zip(z,steps[1:]),1):
        w=len(lift)//2
        out={}
        for a in range(w):
            for t in range(L):
                for h in range(1,min(L-t,n)+1):
                    vals=[]
                    for i in (2*a,2*a+1):
                        g=word([data[-1][i,k,p] for k,p in split(t,h,steps[j-1])])
                        vals.append(star(lift[i,t])@g@lift[i,t+h])
                    out[a,t,h]=polar(sum(vals))
        data.append(out)
    return data


def covariance():
    count=rev=0
    largest=0.
    for n in range(4):
        L=15
        steps=[1,3,6,12]
        v=random_near((8,L),.12)
        z=[random_near((a,L+1),.18) for a in (8,4,2)]
        g=[su(rng.normal(size=(a,L+1,4))) for a in (8,4,2,1)]
        W=g[0][:,:-1]@v@star(g[0][:,1:])
        flip=n*3+1
        W[:,flip]*=-1
        y=[g[j]@x@star(np.repeat(g[j+1],2,axis=0)) for j,x in enumerate(z)]
        raw=joins(v,z,steps)
        rot=joins(W,y,steps)
        mirror=joins(star(v[:,::-1]),[u[:,::-1] for u in z],steps)
        for j,D in enumerate(raw):
            for (a,t,h),A in D.items():
                sign=-1 if t<=flip<t+h else 1
                near(rot[j][a,t,h],sign*g[j][a,t]@A@star(g[j][a,t+h]))
                near(norm(A),1.)
                count+=1
                B=star(mirror[j][a,L-t-h,h])
                if h==steps[j]:
                    near(A,B)
                    rev+=1
                else:
                    largest=max(largest,norm(A-B))
    need(largest>.001)
    print(count,"nested covariance tests,",rev,"full reversals, partial error",round(largest,5))


def joins_price():
    # Compare a normalized mean of products and a product of means.
    # Nested means are not associative, even for two aggregates of
    # the same size.
    v=su(np.array([[1.,4.,0.,0.],[1.,-4.,0.,0.],
                   [1.,0.,2.,0.],[1.,0.,2.,0.]]))
    a=polar(polar(v[0]+v[1])+polar(v[2]+v[3]))
    b=polar(v.mean(0))
    need(norm(a-b)>.2)
    # The mismatch is quadratic or better on a small cone.
    count=0
    for _ in range(160):
        scale=10**rng.uniform(-4,-1)
        w=random_near((5,7),scale)
        eps=max(norm(y-np.eye(2)) for x in w for y in x)
        a=polar(np.sum(polar(w.sum(1)),0))
        b=polar(w.sum((0,1)))
        need(norm(a-b)<=2*eps*eps)
        count+=1
    print(count,"small-error tests for successive means and nonassociativity foil")


def overlap():
    # A matrix word whose neighboring factors share one endpoint.
    # The same input coordinate can be in both factors, and in the
    # corresponding two return factors. Check the active-factor count.
    total=0
    for size in range(1,10):
        edges=list(range(size))
        seen=defaultdict(int)
        for mask in range(1,1<<size):
            S=[j for j in edges if mask>>j&1]
            # Enumerate assignments of one touched endpoint for each mark.
            for w in range(1<<len(S)):
                xs=tuple(sorted(set(q+((w>>a)&1) for a,q in enumerate(S))))
                seen[xs]+=1
        for X,n in seen.items():
            need(n<=16**len(X))
            total+=1
    # Product cost for a fixed occupied set after all isolated tangent
    # terms vanish. Every connected group of size >= 2 pays powers of
    # theta, even if the largest individual derivative has no gain.
    for m in (32,310,5000):
        for size in range(3,18):
            Q=0.
            for mask in range(1,1<<size):
                S={i for i in range(size) if mask>>i&1}
                q=prod(m**(-2 if {i-1,i+1}.isdisjoint(S) else -1) for i in S)
                Q+=q
            need(Q<=4*size/m**2, m,size,Q)
    # A repeated common group at every factor violates bounded incidence.
    need((1<<32)>16)
    print(total,"active sets, run sums and unbounded-incidence foil passed")


if __name__=="__main__":
    exponents()
    covariance()
    joins_price()
    overlap()
