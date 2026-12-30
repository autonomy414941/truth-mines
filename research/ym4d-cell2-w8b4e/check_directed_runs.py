"""Finite path tests for the directed transport estimate.

No use of the Wilson action or of the eventual spectral conclusion.
The smoke tests include reversal, powers with exact remaining time,
rare marks, vanishing transfer eigenvalues and a directed kernel whose
norm is twice its numerical radius.
"""
from itertools import product
from math import sqrt
import numpy as np
from check_slab_moments import model,need,near,power

rng=np.random.default_rng(803146)
probe=np.array([[1.,0.],[0.,1.],[-1.,0.],[0.,-1.]])


def blocks(a,rot,mark):
    n=len(a)
    g=len(probe)
    B=np.zeros((n,g,n,g))
    C=np.zeros_like(B)
    U=np.zeros_like(B)
    for i,j in product(range(n),repeat=2):
        V=(probe@rot[i,j]@probe.T>.9).astype(float)
        U[i,:,j,:]=a[i,j]*V
        active=(probe@mark[i,j]>0).astype(float)
        B[i,:,j,:]=a[i,j]*active[:,None]*V
        C[i,:,j,:]=B[i,:,j,:]*np.linalg.norm(mark[i,j])
    J=np.kron(np.eye(n),np.ones((g,1))/sqrt(g))
    b,c,u=[v.reshape(n*g,n*g) for v in (B,C,U)]
    near(u,u.T)
    need(np.max(b+b.T-u)<=1.e-12)
    return b,c,J


def one(d,h,n,cut,rare):
    T,A,R,e=model(d,n)
    if cut:
        # A scalar zero eigenvalue is harmless with spare time.
        T=np.outer(T[0],T[0])/np.sum(T[0]**2)
        A=power(T,d)
    e*=10**rng.uniform(-1,1)
    if rare:
        e[0]=0.
        e[:,0]=0.
    B,C,J=blocks(A,R,e)
    L=10*d*h+rng.integers(1,2*d+1)
    p=4*h
    Z=np.trace(power(T,L))
    cost=np.sum(power(T,L-d)*A*np.sum(e**2,axis=2))/Z
    value=np.trace(power(T,L-d*h)@J.T@C@power(B,h-2)@C@J)/Z
    need(value>=-1.e-11 and value<=(1.5**(2-h))*sqrt(8)*cost+1.e-10)
    if h<=4 and n<=3:
        direct=0.
        for path in product(range(n),repeat=h+1):
            w=power(T,L-d*h)[path[-1],path[0]]/Z
            for g in probe:
                v=g.copy()
                z=w/len(probe)
                for k,(i,j) in enumerate(zip(path,path[1:])):
                    z*=A[i,j]*(v@e[i,j]>0)
                    if k in (0,h-1):
                        z*=np.linalg.norm(e[i,j])
                    v=R[i,j].T@v
                direct+=z
        near(direct,value)
    r=1.5
    m=0.
    W=C@J
    for s in range(1,h):
        m+=r**(2*(s-1))*np.trace(power(T,L-2*d*s)@W.T@W)/Z
        for z in [1.,1j,np.exp(1j*.63)]:
            U=z*B+z.conjugate()*B.T
            V=power(U,p)@W
            v=np.trace(power(T,L-2*d*(s+p))@V.conj().T@V)/Z
            need(abs(v.imag)<1.e-10 and -.0000001<v.real<=cost+1.e-10)
        W=B@W
    need(m<=8*cost+1.e-11)
    return value/max(cost,1.e-40),m/max(cost,1.e-40)


def examples():
    # The physical slice is a singleton, g is a sign. R=-1 and e=1
    # obey reversal. The accepted directed probe flips + to -.
    B=np.array([[0.,1.],[0.,0.]])
    need(np.linalg.norm(B,2)==1)
    near(np.linalg.eigvalsh((B+B.T)/2)[-1],.5)
    # Retaining the same probe instead would be nonreversing.
    h=80
    need(.5>10**10*sqrt(8)*1.5**(2-h))
    # Unmarked transfers at distinct spectral scales give rare directed
    # events of order rho, so the endpoint bound cannot gain rho^2.
    for q in [1.e-7,1.e-4,1.e-2]:
        h=7
        L=310
        T=np.diag([1.,q**(1/L)])
        Z=np.trace(power(T,L))
        D=np.diag([0.,T[1,1]/2])
        cost=np.trace(power(T,L-1)@(2*D))/Z
        value=np.trace(power(T,L-h)@power(D,h))/Z
        near(value,cost/2**h)
        if q==1.e-7:
            need(value>1000*cost*cost)
    # A long arc can have scaled adjoint powers above budget when
    # the power left for the complementary transfer turns negative.
    T=np.array([[.51,.49],[.49,.51]])
    D=np.array([[.51,0],[0.,0.]])
    z=np.trace(power(T,10))
    A=power(D,7)
    loss=np.trace(power(T,-4)@A.T@A)/z
    need(loss>100)
    print("nonnormal, rare well, nonreversing and negative-time examples",loss)


def recurrence():
    for h in (8,24,64,128,256,512):
        N=(160*h)**3
        price=N*sqrt(8)*1.5**(2-h)
        if h in (64,128,256,512):
            print("h, packing count, packing x directed bound",h,N,price)
    need(price*h**10<1.e-35)
    # A deterministic rotation can evade a single specified stride.
    # Test a set of strides and the projected sign requirement.
    for _ in range(200):
        phi=rng.uniform(0,2*np.pi)
        h=12
        r=1+int(np.argmin(abs(np.sin(.5*phi*np.arange(1,10001)))))
        vec=np.array([[np.cos(i*phi*r),np.sin(i*phi*r)] for i in range(h)])
        need(np.min(vec@np.array([1.,0.]))>.999)
        v=rng.normal(size=(100,2))
        v/=np.linalg.norm(v,axis=1)[:,None]
        fav=v[:,0]>.6
        need(np.all((v[fav]@vec.T)>0))
    print("200 projected recurrence tests")


if __name__=="__main__":
    rows=[one(d,h,n,cut,rare)
          for d,h,n,cut,rare in product((1,2,5),(2,3,4,8,19),(2,3,5),(0,1),(0,1))]
    print(len(rows),"directed transfers, max probability and series ratios",
          np.max(rows,axis=0))
    examples()
    recurrence()
