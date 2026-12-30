"""Finite tests of concentration with only a bound on low rank.

Use normalized probability columns and a separate restriction measure.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil,log2
import numpy as np
from check_shifted_slices import need


def concentration():
    rng=np.random.default_rng(97213)
    tried=0
    for n,r in product([9,48,107],[1,3,7]):
        for _ in range(45):
            pi=rng.dirichlet(np.ones(n))
            # The first block is constant on every low mode. Allow
            # slight perturbations of these modes near that block.
            L=rng.normal(size=(n,r))
            L[:,0]=1.
            m=max(2,n//3)
            L[:m]=L[0]
            L[:m,1:]+=rng.normal(size=(m,r-1))*1.e-4
            V=np.linalg.qr(np.sqrt(pi[:,None])*L)[0]/np.sqrt(pi[:,None])
            need(np.max(np.linalg.norm(V[:m]-V[0],axis=1))<.125)
            w=pi.copy()
            w[m:]=0
            w*=rng.uniform(size=n)
            p=sum(w)
            q=w/p
            f=(np.sign(rng.normal(size=n))*np.exp2(rng.uniform(-13,7,n))
               +20*V[:,-1])
            order=np.argsort(f)
            median=f[order[np.argmax(np.cumsum(q[order])>=.5)]]
            T=(f-median)**2@q
            total=0.
            tails=0.
            for g in [f-median,median-f]:
                for k in range(-60,26):
                    a=2.**k
                    h=np.maximum(0.,np.minimum(a,g-a))
                    v=V@(V.T@(pi*h))
                    need(np.ptp(v[:m])<=.25*a+1.e-11)
                    err=np.dot(pi,(h-v)**2)
                    need(p*(a*a)*sum(q[g>=2*a])<=32*err+1.e-16)
                    total+=err
                    tails+=a*a*sum(q[g>=2*a])
            need(T<=16*tails+1.e-12)
            need(p*T<=512*total+1.e-12)
            tried+=1
    # Global variance need not be small. There can be more than
    # one almost disconnected component of the reversible chain.
    v=np.array([1.,1.,-1.,-1.])
    P=np.eye(4)*.1+np.kron(np.eye(2),np.ones((2,2)))*.45
    P=P*(1-1.e-10)+1.e-10/4
    need(np.var(v)>.99 and v@(v-P@v)/4<1.e-8)
    # Weak second-moment tails alone would lose a logarithm.
    for k in [16,64,256]:
        need(sum(4.**i*4.**(-i) for i in range(k))==k)
    print(tried,"restricted variances, low-mode and weak-tail counterexamples")


def union():
    cases=0
    # First origin choices per level. Constant factors in the width,
    # side and threshold are removed here.
    for m in [4,9,15,16,17,31,32,100,257,1000,4096]:
        h=ceil(log2(m+1))
        J=m-1
        charge=0.
        for r in range(h+1):
            for k in range(J-r+1):
                # 2^(J-k) labels, variance at scale W/L squared.
                charge+=2.**(r-(J-k-r)) if J-k-2*r<1023 else 0.
        need(charge<=8*(m+1))
        need(charge>=m/2)
        cases+=1
    # Paying for two irregular axes at every common-width label
    # at r=0 already gives linear growth in J, and adding the
    # largest r puts a factor of order m^2 on many levels.
    m=256
    r=ceil(log2(m+1))
    need((m-r)*4**r>m**3/2)
    print(cases,"geometric mean-tail sums including m=4096")


def reflected():
    rng=np.random.default_rng(192725)
    for n in [4,10,100]:
        for _ in range(150):
            V=rng.normal(size=(n,4))
            V/=np.linalg.norm(V,axis=1)[:,None]
            p=rng.dirichlet(np.ones(n))
            X=rng.uniform(size=n)**3
            K=(V@V.T)**2
            w=p*X
            need(w@K@p>=w@K@w-2.e-15)
            need(w@K@w>=sum(w)**2/4-2.e-15)
            B=V.T@(w[:,None]*V)
            need(abs(np.trace(B@B)-w@K@w)<1.e-13)
    # Wrong linear estimate when the first reading and the marked
    # half are correlated. Orthogonal unit quaternions suffice.
    p=np.array([.01,.33,.33,.33])
    V=np.eye(4)
    X=np.array([1.,0.,0.,0.])
    need((p*X)@(V@V.T)**2@p<sum(p*X)/4)
    m=F(1)
    vals=[]
    for _ in range(3):
        m=m*m/4
        vals.append(m)
    need(vals==[F(1,4),F(1,64),F(1,16384)])
    print("450 reflected products, false linear bound, joint lower moments",vals)


def spectral():
    # For the common part one charged signal yields a singleton.
    # The triple sign then supplies a lower bound of six on full heat.
    count=0
    for z,x,y,w in product(range(13),repeat=4):
        if min(z,x)<2 or z-3*x+3*y-w<0 or x<w or x+w<2*y:
            continue
        T=z+3*x+3*y+w
        need(T>=6*x and T>=12)
        if y>=2:
            need(T>=16)
        if w>=2:
            need(T>=16)
        count+=1
    for L in range(4,101,2):
        n=L//2
        from itertools import permutations
        small=L**3
        # Each momentum that sees a negative half-translation
        # has one of the following orbit sizes or a larger one.
        for k in [(1,0,0),(1,n,n),(n,n,n),(n,0,0),
                  (1,1,1),(3,1,1),(0,1,1),(n,n,1)]:
            if not any(j%2 for j in k):
                continue
            F={tuple(x*y%L for x,y in zip(z,s)) for z in permutations(k)
               for s in product([1,-1],repeat=3)}
            small=min(small,len(F))
        need(small==(1 if n%2 else 6))
    print(count,"thermal cones, momentum orbits and odd-half exception")



def phases():
    from math import gcd
    rng=np.random.default_rng(32558)
    count=0
    for L in [4,8,12,16,32,52,64,110,256,480,518]:
        for r in range(1,L,2):
            k=L//gcd(r,L)
            need(k>=L&(-L))
            need(len(set((r*j)%L for j in range(k)))==k)
    z=rng.normal(size=(3000,2))+1j*rng.normal(size=(3000,2))
    z[::3,0]=0
    for j in [1,2,3,9,37,99]:
        t=np.abs(z)*np.exp(1j*j*np.angle(z))
        diff=np.abs(t[:,0]-t[:,1])-j*np.abs(z[:,0]-z[:,1])
        need(max(diff)<1.e-10)
        count+=len(z)
    # A character at pi can carry the negative half-shift at bounded
    # rank when the half length is odd.
    for n in range(3,121,2):
        need((-1)**n==-1 and 2*n//gcd(2*n,n)==2)
    print(count,"radial powers and two-adic order example")


if __name__=="__main__":
    concentration()
    union()
    reflected()
    spectral()
    phases()
