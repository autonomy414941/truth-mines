"""Twists in a translated transfer with two simultaneous spectator shifts.
Exact binary quotient and interpolation tests, plus heat inequalities.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, prod
import numpy as np
import mpmath as mp
from check_helical import need,inverse,nullspace

def shear():
    count=0
    for J in range(1,7):
        Q=2**J
        L=4*Q
        for a,b in product(range(Q),repeat=2):
            if a==b==0:
                continue
            x=gcd(a,b,Q)
            p,r,d=a//x,b//x,Q//x
            if p%2==0:
                p,r=r,p
            h,j=inverse(p,d)
            need(h%2==1 and p%2==1 and d%2==0)
            # Columns old A,B,C. New spatial, new time, unchanged.
            T=np.array([[d,h,0],[-p,-j,0],[-r,0,1]],dtype=int)
            need(d*(-j)+h*p==1)
            for t in range(1,6):
                B=np.array([[t,0,0],[p*L//d,L,0],[r*L//d,0,L]])
                C=B@T
                E=[[d*t,h*t,0],[0,L//d,0],[0,h*r*L//d,L]]
                need(np.array_equal(C,E))
                need(np.array_equal(T[0]%2,[0,1,0]))
                K=L//Q;M=t*d;g=L//d
                need(F(t,L)*F(K*K,L*g)==F(M,L*Q**2))
                count+=1
    print(count,"period and area exponents for simultaneous translations")

def quotient(dims,translation):
    # Periods (T,0,a,b), (0,I,0,0), (0,0,X,0), (0,0,0,Y).
    T,I,X,Y=dims
    a,b=translation
    V=prod(dims)
    need(V<=6)
    vertices=list(product(*(range(l) for l in dims)))
    edges={(v,k):4*j+k for j,v in enumerate(vertices) for k in range(4)}
    rows=[0]*len(edges)
    co=[0]*3
    f=0
    def step(v,k):
        t,i,x,y=v
        u,t=divmod(t+(k==0),T)
        c,i=divmod(i+(k==1),I)
        m,x=divmod(x+(k==2)-u*a,X)
        n,y=divmod(y+(k==3)-u*b,Y)
        return (t,i,x,y),(u,c,m,n)
    for v in vertices:
        for k,l in product(range(4),repeat=2):
            if k>=l:
                continue
            vx,ix=step(v,k)
            vy,iy=step(v,l)
            wx,jx=step(vx,l)
            wy,jy=step(vy,k)
            need(wx==wy)
            for e in [(v,k),(vx,l),(vy,k),(v,l)]:
                rows[edges[e]]^=1<<f
            for r,h in enumerate([0,2,3]):
                co[r]|=((ix[h]*jx[1]-iy[h]*jy[1])%2)<<f
            f+=1
    basis=nullspace(rows,f)
    need(len(basis)==3*V+3)
    x=0
    poly=[[0]*(f+1) for _ in range(8)]
    for j in range(1<<len(basis)):
        if j:
            x^=basis[(j&-j).bit_length()-1]
        code=sum(((x&w).bit_count()%2)<<k for k,w in enumerate(co))
        poly[code][x.bit_count()]+=1
    return [[sum((-1)**((k&r).bit_count())*poly[r][e] for r in range(8))
             for e in range(f+1)] for k in range(8)]

def gauge4():
    # After rotation, time is old x, spatial circles labeled
    # old i, old t and old y. The closing displacement is (0,1,1).
    # Use also nontrivial changes when one period has length 1.
    n=0;fail=0
    for T,I,X,Y,p,r in [(1,1,2,2,1,1),(1,1,2,2,1,0),
                         (2,1,2,1,1,0),(1,1,4,1,1,0),(1,1,4,1,3,0),
                         (1,1,3,1,1,0),(1,1,3,1,2,0),(2,1,3,1,1,0)]:
        d=X
        h,j=inverse(p,d)
        P=quotient((T,I,X,Y),(p,r*Y//d))
        R=quotient((1,I,d*T,Y),(h*T,h*r*Y//d))
        for code in range(8):
            u,x,y=(code>>a&1 for a in range(3))
            new=((h*u-j*x)%2)+2*((d*u-p*x-r*y)%2)+4*y
            need(P[code]==R[new],code,new)
            fail+=int(P[code]!=R[code])
            n+=1
        if d%2==0:
            need(P[1]==R[1])
    need(fail>0)
    print(n,'exact four-dimensional binary gauge polynomials, unreoriented labels fail',fail)

def heat():
    rng=np.random.default_rng(771)
    n=0
    for Q in [2,4,8,16]:
        for _ in range(50):
            size=rng.integers(1,100)
            vals=rng.exponential(1,size)
            vals/=vals.sum()
            R=np.zeros((Q,Q))
            for v in vals:
                R[tuple(rng.integers(0,Q,2))]+=v
            H=np.fft.fft2(R)
            C=np.sqrt(vals).sum()
            need(max(vals)>=(1-1.e-12)/C**2)
            need(np.max(abs(H.ravel()[1:]))+1.e-12>=(Q**2/C**2-1)/(Q**2-1))
            m=rng.uniform(.3,12.)
            y=np.exp(-m)*vals
            p=rng.uniform(1,20)
            need((y**p).sum()<=y.sum()**p*(1+1.e-12)+1.e-280)
            n+=1
    # Exact 2D sheet transfer with independent transverse copies.
    # Comparing probabilities at identical active sizes can cost
    # the number of additional spectators even in the dilute limit.
    for t in [1,2,3,6]:
        for l in [1,2,3,5]:
            for M in [1,2,5,9]:
                x=F(3,5)
                u=x**(t*l)
                q=(1-((1-u)/(1+u))**M)/2
                O=sum(comb(M,i)*u**i for i in range(1,M+1,2))
                R=(1+u)**M
                need(q*R==O)
                for p in [2,3,4]:
                    O1=sum(comb(M,i)*u**(i*p) for i in range(1,M+1,2))
                    need(O1<=O**p)
                if M>1:
                    need(q>u/(1+u))
    print(n,"two-dimensional Fourier and power checks, transverse-sheet foil")

def mesh_foil():
    # Matching all early integer powers by integer multiplicities,
    # with a surviving isolated level at time L. The total heat
    # on small fractions of L has log O(L) instead of O(1).
    K=2**14
    n=0
    for L in [10,20,30,50,100,200,400]:
        m=2*L//5
        X=K*m
        data=[(i,(-1)**(m-i)*comb(X,i)*comb(X-i-1,m-i)) for i in range(1,m+1)]
        for t in range(1,m+1):
            need(sum(w*i**t for i,w in data)==X**t,L,t)
            n+=1
        need(sum(abs(w) for i,w in data)<=(6*K)**m)
        for t in [L//2,L]:
            need(sum(abs(w)*i**t for i,w in data)*2**(L//4)<X**t)
        need(sum(abs(w)*i**(L//5) for i,w in data)>X**(L//5)*2**L)
    print(n,'exact early-time cancellations at integer multiplicity, isolated atom survives')

def mesh_growth():
    # Cauchy interpolation with almost uniformly spaced samples
    # after losses on a positive-density subset.
    mp.mp.dps=70
    rng=np.random.default_rng(4567)
    n=0
    for L in [256,512,1024,2048,4096]:
        for sample in range(12):
            # x_j within 1/16 of center x; contour of radius 1/4.
            y=mp.mpf('0.5')
            pts=np.arange(7*L//16,9*L//16)
            good=pts[rng.random(len(pts))>.4]
            m=min(13,len(good)//2)
            if m<3:
                continue
            chosen=good[np.floor(np.arange(m)*len(good)/m).astype(int)]
            node=[mp.mpf(int(r))/L for r in chosen]
            c=mp.mpc(y,'0.0625')
            angle=mp.mpf(sample)*2*mp.pi/12
            b=y+mp.exp(1j*angle)/4
            need(abs(prod((c-x)/(b-x) for x in node))<=(mp.mpf(2)/3)**m)
            weight=sum(abs(prod((c-z)/(x-z) for z in node if z!=x)) for x in node)
            spacing=mp.mpf(len(good))/(2*L)
            need(weight<=(2*mp.e/spacing)**m)
            n+=1
    print(n,'interpolation remainder and separation checks')

def magnetic_foil():
    # A positive spectral comparison in the spectator variable
    # need not propagate a tiny difference at a single size.
    for k in [4,8,16,32,64]:
        A=2**k
        r=F(1,2)
        d=F(1,2**6)
        f=F(1,2**24)
        def traces(s):
            return 1+d**s+A**2*(d*r*r)**s+f**s, 1+2*A*(d*r)**s
        for s in [1,k//2,k,2*k]:
            x,y=traces(s)
            need(x-y==d**s*(1-A*r**s)**2+f**s>0)
        U,V=traces(k)
        W,Z=traces(2*k)
        need((W-Z)*U>2**k*(U-V)*W)
    print('positive spectator traces, strictly ordered at every integer but unstable doubling')

if __name__=='__main__':
    shear()
    gauge4()
    heat()
    mesh_foil()
    mesh_growth()
    magnetic_foil()
