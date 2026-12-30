"""Pixel disks, signed perimeter bounds, torus ball growth and coarea.
All experiments are checks of deterministic parts of the proof.
"""
from math import log,pi,acos,ceil,floor,hypot
from itertools import product,combinations
from collections import Counter
from random import Random
import numpy as np
from line_lab import su, star

rg=Random(73912)
rng=np.random.default_rng(75361)


def ck(x,*w):
    if not x:
        raise ArithmeticError(w)


def pixel(c,r):
    a,b=c
    return {(i,j) for i in range(floor(a-r),ceil(a+r)+1)
            for j in range(floor(b-r),ceil(b+r)+1)
            if (i-a)**2+(j-b)**2<=r*r}


def quadtree(S):
    x0,y0=map(min,zip(*S))
    x1,y1=map(max,zip(*S))
    n=1
    while n<=max(x1-x0,y1-y0):
        n*=2
    def visit(a,b,m):
        T={(a+i,b+j) for i,j in product(range(m),repeat=2)}
        if not T&S:
            return
        if T<=S:
            yield T,m
            return
        q=m//2
        for u,v in product((0,q),repeat=2):
            yield from visit(a+u,b+v,q)
    return list(visit(x0,y0,n))


def boundary(S):
    B=set()
    for a,b in S:
        pts=[(a,b),(a+1,b),(a+1,b+1),(a,b+1),(a,b)]
        for x,y in zip(pts,pts[1:]):
            if (y,x) in B:
                B.remove((y,x))
            else:
                B.add((x,y))
    h=dict(B)
    ck(len(h)==len(B))
    start=u=min(h)
    out=[]
    while u in h:
        v=h.pop(u)
        out.append((u,v))
        u=v
    ck(not h and u==start)
    return out


def disk_checks():
    total=0
    nontrivial=0
    for r in (.8,1.,2.,3.4,7.,13.,31.,64.25):
        for c in ((0,0),(.5,.5),(rg.random(),rg.random())):
            S=pixel(c,r)
            tiles=quadtree(S)
            ranks=Counter(m for _,m in tiles)
            ck(all(m*n<=64*(r+1) for m,n in ranks.items()))
            ck(sum(len(t) for t,m in tiles)==len(S))
            ck(set.union(*(t for t,m in tiles))==S)
            B=boundary(S)
            E={tuple(sorted(e)) for e in B}
            bgs=[(t,boundary(t)) for t,m in tiles]
            for t,B1 in bgs:
                E.update(tuple(sorted(e)) for e in B1)
            elementary={f:[tuple(sorted(e)) for e in boundary({f})] for f in S}
            for a in elementary.values():
                E.update(a)
            for amp in (1.e-5,.02,1.):
                links={}
                paths={tuple(sorted(e)) for F,T in bgs for e in T}
                for e in sorted(paths):
                    q=rng.normal(size=4)*amp
                    q[0]=1.
                    links[e]=su(q)
                # Produce nontrivial face signs by applying random link signs.
                signs={e:rg.choice((-1,1)) for e in sorted(E)}
                fs={f:np.prod([signs[e] for e in l]) for f,l in elementary.items()}
                def theta(B,S):
                    A=np.eye(2)*np.prod([fs[f] for f in S])
                    for x,y in B:
                        e=tuple(sorted((x,y)))
                        v=links[e]*signs[e]
                        A=A@(v if x<y else star(v))
                    return acos(min(1.,max(-1.,A[0,0].real)))
                val=theta(B,S)
                upper=sum(theta(p,t) for t,p in bgs)
                ck(val<=upper+2.e-9, val,upper)
                if upper<pi:
                    nontrivial+=1
                total+=1
    print(total,"disk angle and weighted dyadic covers;",nontrivial,"nontrivial")


def growth(points,L,r0,f):
    # A disk is [center, radius at birth, radius, point indices].
    def diff(x,y):
        return np.remainder(y-x+L/2,L)-L/2
    def dist(x,y):
        return np.linalg.norm(diff(x,y))
    S=[[np.array(p,dtype=float),r0,r0,{i}] for i,p in enumerate(points)]
    initial=r0*len(S)
    ck(f>=initial and f<L/8)
    done=[]
    while len(S):
        mass=sum(q[2] for q in S)
        ratios=[(dist(x,u)/(a+b),i,j)
                for (i,(x,_,a,_)),(j,(u,_,b,_)) in combinations(enumerate(S),2)]
        event=min(ratios,default=(float('inf'),None,None))
        scale,i,j=event
        mult=min(max(1.,scale),f/mass)
        for q in S:
            q[2]*=mult
        if scale>f/mass:
            done+=S
            break
        B=S.pop(j)
        A=S.pop(i)
        x,_,a,Q=A
        y,_,b,P=B
        z=(x+(b/(a+b))*diff(x,y))%L
        ck(dist(x,z)+a<=a+b+1.e-8 and dist(y,z)+b<=a+b+1.e-8)
        S.append([z,a+b,a+b,Q|P])
        done.extend([A,B])
    ck(len(done)<=2*len(points)-1)
    duration=0.
    trimmed=0.
    for x,a,b,Q in done:
        if b<=a+1.e-9:
            continue
        for i,p in enumerate(points):
            d=dist(x,np.array(p,dtype=float))
            if i in Q:
                ck(d<=a+1.e-8)
            else:
                ck(d>=b-1.e-8)
        if len(Q)%2:
            duration+=log(b/a)
            if b>a+4:
                trimmed+=log((b-2)/(a+2))
    if len(points)%2:
        ck(duration>=log(f/initial)-1.e-10)
    ck(trimmed>=duration-10*len(points)/r0)
    return done,duration


def torus():
    for j in (1,3,5,11,21):
        for t in range(20):
            n=50000
            points=[(rg.randrange(-500,500)%n,rg.randrange(-700,700)%n) for _ in range(j)]
            growth(points,n,16.,5000.)
    A,_=growth([(0,4),(1,4),(4094,4)],4096,5.,250.)
    ck(len(A)==5)
    # Starting at an arbitrary negative plaquette fails for a tight pair.
    pts=[(0,0),(1,0),(900,0)]
    ck(sum(hypot(x,y)<200 for x,y in pts)==2)
    _,op=growth(pts,4096,4.,200.)
    _,ev=growth(pts[:2],4096,4.,200.)
    ck(op>2 and ev==0)
    print("100 torus merger tests, cut wrap and parity foils passed")


def coarea(a,b,c):
    # w_e is the log-length of the radii whose pixel boundary uses e.
    x,y=c
    k=np.arange(-ceil(b)-2,ceil(b)+3)
    t=np.hypot(k[:,None]-x,k[None,:]-y)
    ell=np.log(np.clip(t,a,b))
    H=np.diff(ell,axis=0)
    V=np.diff(ell,axis=1)
    cost=np.sum(H**2)+np.sum(V**2)
    ck(max(abs(H).max(),abs(V).max())<=1/a+1.e-14)
    ck(cost<=2*pi*log(b/a)+40/a,cost,a,b)
    ck(abs(cost-2*pi*log(b/a))<=50/a,cost,a,b)
    return cost/log(b/a)


def annuli():
    d=[]
    for j in (4,8,19,50,128,251):
        for c in ((.12,.82),(.5,.5),(0.,0.)):
            for k in (1.01,1.5,2.5):
                a=coarea(j,j*k,c)
                if k==2.5:
                    d.append(a)
    ck(abs(d[-1]-2*pi)<.03)
    # The square norm instead has limiting Dirichlet coefficient eight.
    m=np.arange(250,1000)
    sq=sum(8*m*np.log1p(1/m)**2)/log(4)
    ck(abs(sq-8)<.04 and sq>d[-1]+1.6)
    t=np.linspace(0,pi,100000)
    h=2*np.sin(t/2)
    ck(np.min(h+h*h-t)>=-1.e-14)
    print("54 coarea checks; last circular/square energies per log",d[-1],sq)


if __name__=="__main__":
    disk_checks()
    torus()
    annuli()
