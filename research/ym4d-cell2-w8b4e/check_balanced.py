"""Checks of the two-sided bounded-displacement Wilson proposal."""
from itertools import product, combinations
from math import exp, sin, cos, log, pi, floor, ceil
import numpy as np

from check_tree import tree, potential, shift, color
from line_lab import su, star, norm

rng=np.random.default_rng(324761)


def ck(a,*data):
    if not a:
        raise ArithmeticError(data)


def law():
    count=0
    for n in (2,5,13,47):
        for m in (1,4,25):
            for _ in range(25):
                h=rng.uniform(-10,10,(2,n))
                p,q=np.exp(h)
                if p.sum()<q.sum():
                    p,q=q,p
                Z,H=p.sum(),q.sum()
                f=log(Z/H)
                P=p/Z
                Q=q/H
                T=np.stack([rng.permutation(n) for _ in range(m)])
                I=np.argsort(T,axis=1)
                W=np.minimum(1.,q[T]/p)
                V=np.minimum(1.,p[I]/q)
                a=W.mean(0)
                b=V.mean(0)
                sigma=np.zeros(n)
                for t,w in zip(T,W):
                    sigma[t]+=P*w/(m*a)
                density=(V/a[I]).mean(0)*q
                ck(abs(sigma.sum()-1)<2.e-14)
                ck(np.max(abs(density/Z/sigma-1))<2.e-13)
                ck(abs(sigma@(q/density)-H/Z)<2.e-12)
                ck(np.min(sigma/Q/np.exp(-f)/b)>1-1.e-13)
                for s in (.13,.5,1.,2.35):
                    v=sigma@((sigma/Q)**s)
                    u=Q@((Q/sigma)**s)
                    ck(v<=(1+1.e-12)*exp(-s*f)*(P@(a**(-s))))
                    ck(u<=(1+1.e-12)*exp(s*f)*(Q@(b**(-s))))
                count+=1
    print(count,"finite systems, normalized pushforwards and both moment bounds passed")


def foils():
    # Tiny KL in both directions is not a second moment bound.
    S=np.array([1.-1.e-6,1.e-6])
    P=np.array([1.,1.e-100])
    ck(S@np.log(S/P)<.001 and P@np.log(P/S)<.001)
    ck(S@(S/P)>1.e87)
    # An average displacement cap need not bound reverse divergence.
    # Pay distance one with probability theta to include a target draw.
    for theta in (1.e-5,.02,.37):
        H=theta*S+(1-theta)*P
        ck(S@(S/H)<=1/theta)
    # Dividing by the mean acceptance instead of the input acceptance
    # gives a generally different normalization for a pushforward.
    p=np.array([4.,1.])
    q=np.array([1.,2.])
    a=np.minimum(1.,q/p)
    ck(np.linalg.norm(p/p.sum()-p*a/(p@a))>.3)
    print("small-KL, average displacement and normalization foils passed")


def experiment(L,w):
    points=list(product(range(L), repeat=4))
    edges=[(x,i) for x in points for i in range(4)]
    root=(0,)*4
    A,_=potential(w)
    T=tree(root,(L,)*4)
    h=lambda e: A.get((e[0][0],e[0][1],e[1]),0.)
    phase={e:h(e) for e in edges}
    z={e:rng.choice((-1,1)) for e in edges}
    def gauge(U):
        g={root: np.eye(2)}
        for x in sorted(points,key=sum):
            if x!=root:
                p,i=T[x]
                g[x]=g[p]@U[p,i]
        return g
    def rotate(U,sign):
        g=gauge(U)
        return {e:star(g[e[0]])@color(sign*phase[e])@g[e[0]]@U[e] for e in edges}
    def tag(U):
        return {e:U[e]*z[e] for e in edges}
    def prob(U):
        g=gauge(U)
        X={e:g[e[0]]@U[e]@star(g[shift(e[0],e[1],L)]) for e in edges}
        return {e:2.-2.*abs(v[0,0].real) for e,v in X.items()}
    def real(U,k):
        e,f,g,j=k
        return (U[e]@U[f]@star(U[g])@star(U[j]))[0,0].real
    faces=[]
    for x in points:
        for i,j in combinations(range(4),2):
            k=((x,i),(shift(x,i,L),j),(shift(x,j,L),i),(x,j))
            flip=-1 if (i,j)==(0,1) and x[:2]==(0,0) else 1
            delta=sum(phase[e]*r for e,r in zip(k,(1,1,-1,-1)))-pi*(flip==-1)
            faces.append((k,flip,delta))
    G={x:su(rng.normal(size=4)) for x in points}
    for mag in (1.e-5,1.):
        U={}
        for x,i in edges:
            q=mag*rng.normal(size=4)
            q[0]=1.
            U[x,i]=rng.choice((-1,1))*G[x]@su(q)@star(G[shift(x,i,L)])
        d=prob(U)
        dz=prob(tag(U))
        ck(max(abs(d[e]-dz[e]) for e in edges)<1.e-10)
        left=rotate(U,1)
        right=rotate(U,-1)
        # The representative change comes after the forward and before
        # the inverse rotation.
        C=tag(left)
        D=rotate(tag(C),-1)
        ck(max(norm(D[e]-U[e]) for e in edges)<1.e-10)
        for k,f,delta in faces:
            v=(real(left,k)+real(right,k))/2
            budget=200*(delta*delta+sum(phase[e]**2 for e in k)*sum(max(d[e],0.) for e in k))
            ck(abs(real(U,k)-f*v)<budget+1.e-10)
            ck(abs(f*real(U,k)-v)<budget+1.e-10)
    print("both orientations and representative order",L,w)


def weights():
    for L in (4,8,16,64,100,128,1058,1500,65539):
        n=ceil(log(L,2))
        # A given edge is separated at level j with probability <= 2^j/L.
        # The path errors charge that event to all finer grids.
        for p in range(n):
            a=ceil(L/(2**p))
            W=sum(2**j/L*(ceil(L/2**j)/a)**.5 for j in range(p+1))
            ck(W<=12/a)
    for x in (10.,100.,1000.,1.e6):
        h=1+x
        for i in (0.,.25,.5,1.):
            # b=exp(x), V=L^4>=b^12, a<=2b, n=L^2
            # Coefficient b n h^2/a versus b V/a^5.
            ck(2*log(h)+4*(i*x+log(2))-6*x<-1.)
    print("translation weights, geometric charges and moment radii passed")


if __name__=="__main__":
    law()
    foils()
    experiment(4,2)
    experiment(6,3)
    weights()
