"""Tests for PlanarCarriers. Synthetic field and exact incidence checks."""
from collections import Counter
from fractions import Fraction as F
from math import log2
from random import Random
import numpy as np
from line_lab import su,star,norm
from check_grouped_chain import polar,random_near
from check_retained_paths import halves

rng=Random(726147)
nu=np.random.default_rng(948529)


def need(a,*args):
    if not a:
        raise ArithmeticError(args)


def powers():
    tests=0
    for k in range(1,100):
        kap=F(k,2400)
        a=F(4,3)-kap
        eps=kap/16
        width=1-eps
        g=max(-1,a-F(4,3)+F(1,3)-width,-F(2,3)+F(1,3)-width)
        need(g==a-2+eps)
        # At height h the smoothing width is capped at b^(2/3).
        for h in [F(j,90) for j in range(121) if F(j,90)<a]+[a]:
            p=min(h,F(2,3))
            loss=max(h+g-p,h+p-2,h-2)
            need(loss<=-kap)
            tests+=1
        # In the comparison with two small squares one starts with
        # b^-1, and caps at b^1/2.
        for h in [F(1,3),F(1,2),F(2,3),a]:
            d=min(h,F(1,2))
            need(max(h-1-d,h+d-2)==max(-1,h-F(3,2)))
        need(a-F(1,3)<1)
    a=F(4,3)
    # No strictly negative power at the endpoint. Without row sharing
    # both terms cannot vanish near the claimed endpoint.
    need(min(max(a+a-2-F(i,30),a+F(i,30)-2) for i in range(51))==0)
    need(min(max(a+a-F(4,3)-F(i,30),a+F(i,30)-2)
             for i in range(51))>=F(1,3))
    print(tests,"aspect checks, failures at equality and without sharing")


def lead(s,z):
    t=1
    while t<s:
        x=0 if t==1 else t*z//s
        y=2*t*z//s
        yield rng.randrange(t,2*t),x,y
        t*=2


def samples(N):
    s=1<<(N.bit_length()-2)
    z=rng.randrange(2*s)
    left=list(lead(s,z))
    right=[(N-t,y,x) for t,x,y in reversed(list(lead(s,z)))]
    terms=[]
    u=v=0
    for i,x,y in left+right+[(N,0,0)]:
        need(x==v and i>u)
        terms.extend(((j,x,0),1) for j in range(u,i))
        terms.extend(((i,k,1),1 if y>x else -1)
                     for k in (range(x,y) if x<y else reversed(range(y,x))))
        u,v=i,y
    need(len(terms)==N+2*z and len(set(k for k,w in terms))==len(terms))
    need(all(i not in (0,N) for (i,y,t),w in terms if t==1))
    return terms


def geometry():
    cases=trials=0
    for w in (4,8,16,32,64):
        for N in (w,w+1,2*w-1):
            q=halves(w,N,0)
            # Add the right lead. Strictly interior transverse steps.
            a=sum(v*v for v in q.values())
            need(a*2<=60*(1+log2(w)))
            need(not any(i==0 and d==1 for i,j,d in q))
            cases+=1
    for _ in range(1600):
        r=2**rng.randint(1,9)
        n=r*rng.randint(4,256)+rng.randrange(r)
        N=n//r
        edges=samples(N)
        for (x,y,axis),sign in edges:
            # The V step and its two short caps, axial bounds inclusive.
            if axis==0:
                for z in (x,x+1):
                    u=z*r+(1 if z<N else -1)*(r-1)
                    need(0<=u<=N*r)
            else:
                need(0<=x*r<=x*r+r-1<=N*r)
        need(0<=n-N*r<r)
        trials+=len(edges)
    # At pitch 1 all labels can contribute in a bounded neighborhood.
    # At microscopic pitch with physical support radius r the incidence
    # would grow quadratically.
    a=[(x,y,d) for x in range(-5,6) for y in range(-5,6) for d in (0,1)]
    max_inc=max(sum(x-1<=p<=x+2 and y-1<=q<=y+2 for x,y,d in a)
                for p in range(-5,6) for q in range(-5,6))
    need(max_inc==32)
    need(2*65**2>200*max_inc)
    print(cases,"exact loads,",trials,"steps fit, coarse label multiplicity",max_inc)


def evaluate(path,B):
    P=np.eye(2)
    for e,sign in path:
        P=P@(B[e] if sign>0 else star(B[e]))
    return P


def geometry_gauge():
    trials=0
    maxdiff=0.
    for N in (4,5,9,15,17,31):
        for _ in range(20):
            # Flat underlying connection. At every vertex change the
            # cap by direction. Interior straight runs cancel exactly.
            G=su(nu.normal(size=(N+2,N+2,4)))
            p=random_near((N+2,N+2,2),.006)
            y=su(nu.normal(size=(N+2,N+2,4)))
            maxerr=max(norm(u-np.eye(2)) for row in p for pair in row for u in pair)
            B={}
            T={}
            for x in range(N+1):
                for z in range(N+1):
                    for d in (0,1):
                        b,c=x+1-d,z+d
                        U=G[x,z]@star(G[b,c])
                        e=x,z,d
                        B[e]=star(p[x,z,d])@U@p[b,c,d]
                        # Additional gauge and a seam crossing in x.
                        sign=-1 if x==N//2 and d==0 else 1
                        T[e]=sign*y[x,z]@B[e]@star(y[b,c])
            paths=[samples(N) for j in range(10)]
            E=[]
            for path in paths:
                P=evaluate(path,B)
                runs=1+sum(a[0][2]!=b[0][2] for a,b in zip(path,path[1:]))
                need(norm(P-G[0,0]@star(G[N,0]))<2*runs*maxerr+1.e-10)
                E.append(P)
                trials+=1
            R=polar(sum(E))
            H=polar(sum(evaluate(path,T) for path in paths))
            maxdiff=max(maxdiff,norm(H+y[0,0]@R@star(y[N,0])))
    need(maxdiff<1.e-10)
    print(trials,"noncommuting run checks, gauge/center discrepancy",maxdiff)


def sharing():
    # Constant caps preserve disjoint coefficient supports. Increments
    # of two caps can coincide in all rows, so no saving is charged.
    for N in (2,4,8,16,64):
        D=su(nu.normal(size=(N,4)))
        E=su(nu.normal(size=(N,4)))
        X=su(nu.normal(size=(N,4)))
        A=D@X@E
        need(abs(sum(norm(x/N)**2 for x in A)-1/N)<1.e-12)
        # All rows using the same variable, aligned through caps.
        B=D@star(D)@X[0]@star(E)@E
        need(abs(norm(B.mean(0))**2-1.)<1.e-12)
    # A coherent per-step cap error can produce O(1) displacement if
    # a turn is inserted at every step, despite errors O(1/N).
    N=2048
    A=su(np.array([1.,1/N,0.,0.]))
    need(norm(np.linalg.matrix_power(A,N)-np.eye(2))>.9)
    print("disjoint and shared support foils; dense-turn drift verified")


if __name__=="__main__":
    powers()
    geometry()
    geometry_gauge()
    sharing()
