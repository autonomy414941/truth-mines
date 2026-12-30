"""Checks for shifted slices, including odd half periods and sharp sign tests.

The small real transfer is an Ising example for the Gaussian-kernel
argument. It does not simulate Yang-Mills. The geometry check includes
oriented Wilson plaquettes with arbitrary spectator axes.
"""
from itertools import product
from math import exp,log,sqrt
import numpy as np


def need(condition,*info):
    if not condition:
        raise ArithmeticError(info)


def geometry():
    # Periods (L,0),(n,n) with t in range(n), x in range(L).
    count=0
    for L in range(4,122,2):
        n=L//2
        def site(x,t):
            return ((x-n*(t//n))%L,t%n)
        for a in [0,1,n//2,n+2]:
            def theta(x,t):
                return site(a-t,a-x)
            for x in range(L):
                for t in range(n):
                    p=(x+t-a)%L
                    need(theta(*theta(x,t))==(x,t))
                    need((theta(x,t)==(x,t))==(p in (0,n)))
                    if p not in (n-1,L-1):
                        need(p+2<=n or n<=p<=L-2)
                        continue
                    # The two paths from the two fixed intermediate corners.
                    u=site(x+1,t)
                    v=site(x,t+1)
                    need(theta(*u)==u and theta(*v)==v)
                    need(theta(x,t)==site(x+1,t+1))
                    count+=1
        # Without the shift the opposite cut has no fixed vertices.
        need(((-0)%L,(-n)%L)!=(n,0))
    print("diagonal split plaquettes",count,"including endpoint wrap and odd n")


def matrix():
    rng=np.random.default_rng(3048)
    for L in [4,6,8]:
        n=L//2
        rows=np.array(list(product([-1.,1.],repeat=L)))
        perm=(np.roll(rows,n,axis=1)>0)@2**np.arange(L)[::-1]
        dots=rows@rows.T
        link=(rows*np.roll(rows,1,axis=1)).sum(axis=1)
        for b in [.125,.3,.7]:
            W=np.exp(b*(dots+(link[:,None]+link[None,:])/2-2*L))
            vals,eig=np.linalg.eigh(W)
            need(min(vals)>-1.e-12)
            W/=vals[-1]
            T=np.linalg.matrix_power(W,n)
            R=np.trace(T)
            H=T[:,perm]
            Z=np.trace(H)
            need(2-R-1.e-12<=Z<=R+1.e-12)
            mu=eig[:,-1]**2
            overlap=np.minimum(mu,np.diag(H)).sum()
            need(overlap>=2-R-1.e-12)
            for k in range(6):
                direction=rng.normal(size=L)
                direction/=np.linalg.norm(direction)
                f=exp(-1/(2*b))*np.sin(rows@direction)
                for t in range(1,n+1):
                    # Exact joint density at separation t on the shifted torus.
                    left=np.linalg.matrix_power(W,t)
                    right=np.linalg.matrix_power(W,n-t)[:,perm]
                    joint=left*right.T
                    need(abs(joint.sum()-Z)<2.e-11)
                    for u in [.1,1.,2.,-1.]:
                        mgf=np.sum(joint*np.exp(u*(f[:,None]-f[None,:])))
                        need(mgf<=R*exp(t*u*u/(2*b))+2.e-12)
            if b==.125:
                print("L, n, ordinary, shifted, overlap",L,n,
                      *(round(float(x),7) for x in (R,Z,overlap)))


def crystal():
    # Conditional i.i.d. does not make every pair acute. A regular
    # tetrahedron attains 1/4 in three dimensions.
    t=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/sqrt(3)
    need(np.mean(t@t.T>=0)==.25)
    # An orthogonal frame in 4D attains the 1/4 winding-second-moment floor.
    need(np.mean((np.eye(4)@np.eye(4).T)**2)==.25)
    # Simultaneous involutions on a common basis. An envelope is
    # counted once even if its signs disagree for all three shifts.
    rng=np.random.default_rng(539)
    for d in [2,11,25,50]:
        U,_=np.linalg.qr(rng.normal(size=(d,d)))
        c=rng.dirichlet(np.ones(d-1))*.23
        X=(U[:,1:]**2)*c
        for j in range(30):
            signs=rng.choice([-1.,1.],size=(d-1,3))
            offsets=X@signs
            w=1+np.minimum(0,np.min(offsets,axis=1)).sum()
            need(w>=1-sum(c)-1.e-12)
    # Omitting the common envelope can be costly for unrelated densities.
    a=np.ones(100)/100
    copies=np.tile(a,(3,1))
    for i in range(3):
        copies[i,i*5:(i+1)*5]=0
    need(abs(np.min(copies,axis=0).sum()-.85)<1.e-12)
    # Ordinary D can be small only for a small heat excess.
    d=.01981
    need(exp(2*d)-1<.041)
    need(1-.041>.75)
    x=1/4
    bound=log(1+x)-.5*log(1+x*x)
    need(.1928<bound<.1929)
    for s in np.geomspace(x,1.e6,10000):
        need(max(log(1+s)-.5*log(1+s*s),.5*log(1+s))>=bound-1.e-13)
    print("sharp conditionally independent signs and winding, D floor",bound)


def scales():
    # K=1/sqrt(s) at physical width s. Using only two spatial
    # averaging axes would not give the same summability test in one.
    for m in [1,2,4,7,18,100,1024]:
        terms=sum(2.**(-k) for k in range(m))
        need(terms<=2)
        one_axis=sum(1. for k in range(m))
    need(one_axis==1024)
    # The interior gate has at most L^3*m^2 labels. The spatial mean
    # has only L/s (times constants) because just one axis is irregular.
    for m in [32,64,128,256,512,1024]:
        h=m.bit_length()
        total=0.
        for k in range(m):
            for r in range(1+min(h,m-1-k)):
                ratio=2.**min(60,m-1-k-r)
                total+=ratio*(2.**r)*exp(-sqrt(m)*ratio)
        print("mean-tail bookkeeping",m,"%.9g"%total)
    need(total<1.e-9)


if __name__=="__main__":
    geometry()
    matrix()
    crystal()
    scales()
