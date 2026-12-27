"""Nonabelian character orientation, triangular lag and two-column Schur tests."""
import itertools as it
import cmath
import numpy as np
from scipy.linalg import block_diag
from numpy.linalg import norm,det,eigvalsh,solve
from fractions import Fraction as Q
from math import floor
def check(x,y):
    assert norm(x-y)<1e-8*(1+norm(y)), (x,y)
def oriented():
    H=list(it.product(it.permutations(range(3)),range(5)))
    m=len(H)
    def mul(a,b):
        return tuple(a[0][j] for j in b[0]),(a[1]+b[1])%5
    def chi(a):
        return (sum(i==j for i,j in enumerate(a[0]))-1)*cmath.exp(2j*cmath.pi*a[1]/5)
    for g in H:
        check(sum(chi(a).conjugate()*chi(mul(a,g)) for a in H),m/2*chi(g))
    N=55
    R=np.random.default_rng(615)
    labels=[H[R.integers(m)] for i in range(2*N)]
    trace=R.normal(size=2*N)
    co=[trace[i]*chi(g) for i,g in enumerate(labels)]
    co[0]=0
    def V(t):
        return -sum(co[i]*(t-i) for i in range(t))
    for t in range(1,N+1):
        z=-sum(co[j-i] for i in range(t) for j in range(t,2*t))
        check(z,V(2*t)-2*V(t))
    assert abs(z.imag)>1
    print("S3 x C5, nonreal degree two",m,"labels,",N,"consecutive windows")
def blocks(n=2000):
    rng=np.random.default_rng(97531)
    def r(i,j): return rng.normal(size=(i,j))+1j*rng.normal(size=(i,j))
    def eye(i):return np.eye(i,dtype=complex)
    def a(x):return x.conj().T
    def sq(x):return x@a(x)
    def expand(x):return np.kron(x,eye(2))
    noncommuting=0
    for _ in range(n):
        k=2*rng.integers(2,5)
        d=2*rng.integers(1,5)
        b=2*rng.integers(1,8)
        D=sq(r(d,d))/12-eye(d)
        B=r(d,k)
        K=sq(r(k,k))/9-rng.uniform(.3,.99)*eye(k)
        U=expand(np.vstack([np.diag(np.sqrt(rng.random(k//2)/3)) for i in range(3)]))
        z=np.repeat(rng.uniform(0,.99,k//2),2)
        i=rng.integers(k//2)*2
        e=eye(k)[:,i:i+2]
        def deform(z):
            Z=np.diag(z)
            W=eye(k)+Z@K
            T=solve(W,Z)
            KK=K-K@T@K
            BB=B-B@T@K
            A=np.block([[D-B@T@a(B),BB@a(U)],[U@a(BB),eye(len(U))/b+U@KK@a(U)]])
            return det(W),A,np.vstack([BB@e,U@KK@e]),a(e)@KK@e
        g,A,p,c=deform(z)
        if norm(A@sq(p)-sq(p)@A)>1e-6:noncommuting+=1
        h=rng.random()*(1-z[i])
        z[i:i+2]+=h
        g1,A1,p1,c1=deform(z)
        H=eye(2)+h*c
        check(g1,g*det(H))
        check(A1,A-h*p@solve(H,a(p)))
        check(p1,p@solve(H,eye(2)))
        check(c1,c@solve(H,eye(2)))
        # A full positive pivot varying over a non-scalar lift.
        r0=sq(r(2,2))/4+.001*eye(2)
        C=r0-eye(2)
        s=rng.uniform(0,1)
        W=eye(2)+s*C
        T=C@solve(W,eye(2))
        rest=C-s*C@solve(W,C)-np.trace(T)/2*eye(2)
        check(np.trace(rest),0)
        check(T-np.trace(T)/2*eye(2),rest)
        assert min(eigvalsh(C-T))>=-1e-9
    print("Complex block steps",n,"noncommuting references",noncommuting)
def sign():
    for d in range(2,24):
        for k in range(1,d*14):
            x=Q(k,d)
            a=Q(1)
            for j in range(floor(x)+2):
                a*=x-j
            assert a<0 if x.denominator>1 else a==0
    print("Falling products verified")
if __name__=='__main__':
    oriented()
    blocks()
    sign()
