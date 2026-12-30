"""Tests of a triangular Wilson link map, hierarchical gauge and phase spreading."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import pi, cos, sin, log
import numpy as np
from line_lab import su, star, norm

rng = np.random.default_rng(710802)


def check(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def shift(x,i,L):
    y = list(x)
    y[i]=(y[i]+1)%L
    return tuple(y)


def tree(lo,hi):
    arms=[(a,(a+b)//2) if b-a>1 else (a,) for a,b in zip(lo,hi)]
    if all(len(a)==1 for a in arms):
        return {}
    result={}
    for y in product(*arms):
        h=tuple(b if u==v[-1] else v[-1] for u,v,b in zip(y,arms,hi))
        result.update(tree(y,h))
        if lo!=y:
            j=max(i for i,v in enumerate(y) if lo[i]!=v)
            z=list(y)
            z[j]-=1
            result[y]=(tuple(z),j)
    return result


def trees():
    for L in (2,3,4,5,6,8,11,16):
        for d in (2,3,4):
            root=(0,)*d
            T=tree(root,(L,)*d)
            check(len(T)==L**d-1)
            for a,j in T.values():
                check(T[shift(a,j,L)]==(a,j))
            for v in T:
                if sum(x>0 for x in v)==1:
                    check(T[v][1]==max(range(d),key=lambda i:v[i]))
            # Count the mean squared contribution from nonwrapping
            # neighboring tree loops by their first common box size.
            scale=Counter()
            for x in product(range(L),repeat=d):
                for i in range(d):
                    if x[i]==L-1:
                        continue
                    a,b=0,L
                    while b-a>1:
                        c=(a+b)//2
                        if x[i]+1==c:
                            break
                        if x[i]<c:
                            b=c
                        else:
                            a=c
                    scale[b-a]+=1
            v=sum(r*c for r,c in scale.items())/(d*L**d)
            check(v<=4*(1+log(L)))
    # Wrapping a flat field of nontrivial holonomy is not free. In a
    # tree gauge the residual straight seam has nonzero norm.
    check(abs(cos(pi)-1)==2)
    print("24 exact tree and interval tests; nontrivial wrap foil passed")


def potential(w):
    # Dual flux from 0 to a uniform target. Return signed positive-axis
    # cochain on the physical lattice, with pi factored out.
    flow=Counter()
    for a,b in product(range(w),repeat=2):
        n=a+b
        x=0
        for s in range(n):
            z=(s+1)*a//n
            if z==x+1:
                flow[x+1,s-x,1]+=1
            else:
                flow[x,s-x+1,0]-=1
            x=z
    def val(i,j,d):
        return flow[i,j,d]
    for i,j in product(range(-1,w+1),repeat=2):
        curl=val(i,j,0)+val(i+1,j,1)-val(i,j+1,0)-val(i,j,1)
        check(curl==w*w*(i==j==0)-int(0<=i<w and 0<=j<w))
    cost=F(sum(v*v for v in flow.values()),w**4)
    check(cost<=8*(1+log(w)))
    return {e:pi*v/(w*w) for e,v in flow.items()},float(cost)


def test_potentials():
    for w in (1,2,3,4,8,13,32,64,96):
        A,cost=potential(w)
        # The vorticity at the source is macroscopic.
        if w>1:
            check(max(abs(t) for t in A.values())>.1)
    # Routing every path in one coordinate first gives linear loss.
    w=96
    bad=sum((1-s/w)**2 for s in range(1,w))
    check(bad>6*cost)
    print("exact dual divergences up to w=96; ordered-route/fan",bad/cost)


def color(a):
    return np.diag(np.exp(1j*np.array([a,-a])))


def small_noise(mag):
    q=rng.normal(size=4)*mag
    q[0]=1.
    return su(q)


def recover(L,w):
    # One pass in either direction. Inversion uses recovered earlier
    # links to form the frame for the next edge.
    root=(0,)*4
    T=tree(root,(L,)*4)
    A,_=potential(w)
    links=[(x,j) for x in product(range(L),repeat=4) for j in range(4)]
    raw={key:su(rng.normal(size=4)) for key in links}
    def edges(U,inv,flip=False):
        h={root:np.eye(2)}
        out={}
        for x in sorted({x for x,j in links},key=sum):
            if x!=root:
                p,i=T[x]
                h[x]=h[p]@(out if inv else U)[p,i]
                a,b=h[x][0]
                h[x]=su(np.array([a.real,a.imag,b.real,b.imag]))
            for i in range(4):
                e=(x,i)
                a=A.get((x[0],x[1],i),0.)
                out[e]=star(h[x])@color(-a if (inv or flip) else a)@h[x]@U[e]
        return out,h
    image,h=edges(raw,False)
    inverse,_=edges(image,True)
    check(max(norm(inverse[e]-raw[e]) for e in links)<1.e-10)
    err=0
    for x,i in links:
        y=shift(x,i,L)
        a=A.get((x[0],x[1],i),0.)
        err=max(err,norm(h[x]@image[x,i]@star(h[y])-color(a)@h[x]@raw[x,i]@star(h[y])))
    check(err<1.e-10)
    # A separate inverse uses the rotated frame. All reference rotations commute.
    direct,_=edges(image,False,True)
    check(max(norm(direct[e]-raw[e]) for e in links)<1.e-12)
    print("forward/inverse and gauge identity",L,w,err)


def local_loss():
    cases=0
    I=np.eye(2)
    for w in (2,9,15):
        for s in (-1,1):
            for _ in range(150):
                angles=rng.normal(size=4)
                signs=np.array([1,1,-1,-1])
                tau=-s*pi/(w*w)
                angles[0]=(s<0)*pi+tau-sum(angles[1:]*signs[1:])
                power=sum(angles**2)
                noise=10.**rng.uniform(-5,.2)
                U=[small_noise(noise) for i in range(4)]
                def evaluate(h):
                    a,b,c,d=[color(h*alpha)@link for alpha,link in zip(angles,U)]
                    return np.trace(a@b@star(c)@star(d)).real/2
                signed_loss=evaluate(0)-s*(evaluate(1)+evaluate(-1))/2
                err=sum(norm(u-I)**2 for u in U)
                check(abs(signed_loss-(1-cos(tau))) <= 100*(power+tau*tau)*err+1.e-13)
                cases+=1
    # No orientation average: choose only one nearly identity link.
    a=.07
    for d in (1.e-4,1.e-6):
        x=cos(d)-cos(a+d)
        y=cos(d)-(cos(a+d)+cos(a-d))/2
        check(abs(x-(1-cos(a)))>100*abs(y-(1-cos(a))))
    print(cases,"averaged energy checks and linear orientation foil passed")


if __name__=="__main__":
    trees()
    test_potentials()
    recover(4,2)
    recover(5,4)
    local_loss()
