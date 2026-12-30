"""Checks for doubling a diagonal half, its cost, and array averaging.

All spin partition functions use exact finite sums via transfer matrices.
The spin example tests identities, not the SU(2) numerical threshold.
"""
from itertools import product
from math import log, exp, sqrt
import numpy as np


def need(ok,*what):
    if not ok:
        raise ArithmeticError(what)


def near(a,b):
    need(np.allclose(a,b,rtol=4.e-10,atol=1.e-13),a,b)


def geometry():
    pairs=cuts=0
    for L in range(4,86,2):
        n=L//2
        def lifted(x,t):
            return (x%L,t%L)
        def joined(x,t):
            return ((x-n*(t//n))%(2*L),t%n)
        # The two shapes share their entire half-chart. The other
        # end of the chart is identified differently upon closing.
        for a in [-2,0,5]:
            for chart in (lifted,joined):
                full=set()
                for x,u in product(range(L),range(L)):
                    t=a+u-x
                    full.add(chart(x,t))
                    sx,st=a-t,a-x
                    if u in (0,n):
                        other=chart(sx,st)
                        if u==0 or chart==joined:
                            need(other==chart(x,t))
                        else:
                            need(other==chart(x+n,t-n)!=chart(x,t))
                        cuts+=1
                    if u in (n-1,L-1) and chart==joined:
                        need(chart(sx,st)==chart(x+1,t+1))
                        # Both split corners fixed, including near a wrap.
                        need(chart(sx,st-1)==chart(x+1,t))
                        need(chart(sx-1,st)==chart(x,t+1))
                    if chart==joined:
                        need(chart(x+n,t+n)==chart(x,t)==chart(x+L,t-L))
                    pairs+=1
                need(len(full)==L**2)
        # A central sub-band of span <n fits a diagonal half whichever
        # translated plane is used as its lower edge.
        if n>=12:
            for W in [1,n//12]:
                a=W+1
                for d in [1,n//12]:
                    vals=[-W,W,2*(a+d)-W,2*(a+d)+W]
                    need(max(vals)-min(vals)<n)
    print(pairs,"cover sites and",cuts,"boundary identifications")


def ordinary(b,m,k):
    x=np.array(list(product([-1.,1.],repeat=m)))
    v=(x*np.roll(x,1,axis=1)).sum(axis=1)-m
    T=np.exp(b*(x@x.T-m+(v[:,None]+v[None,:])/2))
    return np.trace(np.linalg.matrix_power(T,k))


def diagonal(b,L):
    n=L//2
    x=np.array(list(product([-1.,1.],repeat=L)))
    perm=(np.roll(x,n,axis=1)>0)@2**np.arange(L-1,-1,-1)
    K=np.exp(b*(x@(x+np.roll(x,-1,axis=1)).T-2*L))
    B=np.linalg.matrix_power(K,n)
    near(B.T,B[:,perm])
    pair=B*B.T
    square,cover=pair.sum(),(B*B).sum()
    near(square,ordinary(b,L,L))
    # A quarter-shift at time n on width 2L. Check directly at L=4.
    if L==4:
        y=np.array(list(product([-1.,1.],repeat=2*L)))
        v=(y*np.roll(y,1,axis=1)).sum(axis=1)-2*L
        T=np.exp(b*(y@y.T-2*L+(v[:,None]+v[None,:])/2))
        p=(np.roll(y,n,axis=1)>0)@2**np.arange(2*L-1,-1,-1)
        need(not np.array_equal(p[p],np.arange(len(y))))
        near(cover,np.trace(np.linalg.matrix_power(T,n)[:,p]))
    rect=ordinary(b,n,2*L)
    half=ordinary(b,n,L)
    need(square<=cover*(1+1.e-11)<=rect*(1+2.e-11)<=half**2*(1+3.e-11))
    prob=pair/square
    ref=B*B/cover
    # The L^2 density bound on the half-chart is attained here.
    near(np.sum(prob*prob/ref),(cover/square)**2)
    # The ordinary diagonal reflection is not positive on a
    # half-observable that sees the far boundary.
    a=x[:,0]-x[:,n]
    op=np.sum(prob*a[None,:]*a[perm][None,:])
    need(op<0)
    # An event can be more frequent on the ordinary half.
    need(np.sum(np.maximum(prob-ref,0))>1.e-9)
    for c in [-.9,-.4,.3,.8]:
        event=B.T>B*exp(c)
        need(prob[event].sum()<=cover/square*sqrt(ref[event].sum())+1.e-13)
    return log(cover/square),log(rect/square),log(half**2/square)


def vector_cost():
    # At radius W use floor(L/W)^2 disjoint spectator translates.
    # Prices decrease as r^(-3/2) under spatial averaging.
    total=0
    for N in [1,5,8,64,128,512,1024]:
        for D in [0,.7,3,600,1.e10]:
            s=0.
            for j in range(N):
                price=sum(2.**(-r)*sqrt(1+D*4.**(r-j))
                          for r in range(j+1))
                need(price<=2+(j+1)*2.**(-j)*sqrt(D)+1.e-11)
                s+=price**2
            need(s<=8*N+6*D+1.e-10)
            total+=N
    print(total,"array sums. One cost per scale without sharing would grow as N D")
    # Abstract counterexample to removing the normalization loss.
    # In one permutation orbit the two amplitudes can be very different.
    B=np.array([1.,.01])
    prob=B*B[::-1]/np.sum(B*B[::-1])
    ref=B**2/np.sum(B**2)
    need(prob[1]>40*sqrt(ref[1]))


if __name__=="__main__":
    geometry()
    for L in (4,6,8):
        print("L",L,"log ratios, cover, rectangle, two half periods")
        for b in (.08,.33,.46,.72):
            print(" ",b,*(round(v,10) for v in diagonal(b,L)))
    vector_cost()
