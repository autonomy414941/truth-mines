"""Operator tilt with an auxiliary sphere (finite cyclic orbit tests).
Fixed seeds. All path sums use finite matrix products, no sampling error.
"""
import numpy as np
from math import factorial,cos,pi
from check_reversal import schatten
from line_lab import star
rng=np.random.default_rng(954631)


def need(a,*data):
    if not a:
        raise ArithmeticError(data)


def split_skew():
    tests=0
    for d in (2,5,21):
        for _ in range(60):
            Q,_=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
            x=rng.normal(size=d)
            x[x<0]*=10**rng.uniform(-4,.0)
            H=(Q*x)@star(Q)
            V=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            D=(V-star(V))*10**rng.uniform(-4,0)
            for p in (2.,2.01,4.,7.,16.,32.):
                lhs=schatten(H+D,p)**p
                a=sum(max(0,t)**p for t in x)
                b=sum(max(0,-t)**p for t in x)
                rhs=(a**(2/p)+8*schatten(D,p)**2)**(p/2)+2**(p/2)*b
                need(lhs<=rhs*(1+1.e-12),p,lhs,rhs)
                tests+=1
    # A small negative part can be harmless in a high moment. Discarding
    # it entirely is false for a negative one-dimensional transfer.
    x=-np.eye(2)
    need(schatten(x,4)**4>1.9)
    # No first-order gain with a non-skew insert, even on a line.
    need(1.01**2>1+8*.01**2)
    print(tests,"signed skew perturbations and two foils passed")


def trace_coefficient(A,s,phi,L,h,k,m,clip):
    n=len(A)
    M=A.shape[0]*m
    K=np.zeros((M,M))
    for i in range(n):
        for j in range(n):
            for t in range(m):
                K[m*i+t,m*j+(t+s[i,j])%m]=A[i,j]
    need(np.max(abs(K-K.T))<1.e-12)
    # One-step difference. Apply a mask on pairs, uniform in
    # the auxiliary variable (so the degree stays one).
    q=phi.reshape(-1)
    diff=q[None,:]-q[:,None]
    if clip:
        variation=np.array([[np.linalg.norm(phi[i]-np.roll(phi[j],-s[i,j]))
                         for j in range(n)] for i in range(n)])
        mask=variation<np.median(variation[np.triu_indices(n,1)])
        need(np.sum(mask)>n and not np.all(mask))
        diff*=np.kron(mask,np.ones((m,m)))
    skew=K*diff
    need(np.max(abs(skew+skew.T))<1.e-11)
    # Baseline rotation close to the identity on a fixed cutoff.
    w=np.arange(m)*2*pi/m
    bare=np.kron(A,np.eye(m))
    start=np.kron(np.linalg.matrix_power(A,L-h),np.ones((m,m))/m)
    Z=np.trace(np.linalg.matrix_power(A,L))
    samples=[]
    for cutoff in (0,k,2*k,m//2):
        modes=range(-cutoff,cutoff+1)
        F=np.exp(1j*np.outer(w,list(modes)))/np.sqrt(m)
        Q=np.kron(np.eye(n),F)
        H=star(Q)@K@Q
        W=star(Q)@start@Q
        ac=star(Q)@bare@Q
        need(np.linalg.eigvalsh(ac).min()>-1.e-11)
        delta=np.linalg.norm(H-ac,2)
        need(np.linalg.eigvalsh(H).min()>=-delta-1.e-11)
        poly=[star(Q)@(K*diff**j)@Q/factorial(j) for j in range(2*k+1)]
        term=[np.eye(len(H))]+[np.zeros_like(H)]*(2*k)
        for _ in range(h):
            term=[sum(term[a]@poly[t-a] for a in range(t+1)) for t in range(2*k+1)]
        val=np.trace(W@term[-1])*factorial(2*k)/Z
        need(abs(val.imag)<1.e-10)
        samples.append(val.real)
    for v in samples[1:]:
        need(abs(v-samples[-1])<1.e-10*max(1.,abs(v)),samples)
    return samples


def rotations():
    tests=0
    for m in (11,17):
        w=np.arange(m)*2*pi/m
        n=4
        x=rng.uniform(.1,1.,(n,n))
        A=x@x.T
        A/=np.linalg.eigvalsh(A)[-1]
        s=rng.integers(-2,3,size=(n,n))
        s=s-s.T
        f=rng.uniform(-1.,1.,size=(n,2))
        phi=f@np.stack([np.cos(w),np.sin(w)])
        for h in (2,4,7):
            for k in (1,2):
                for clip in (False,True):
                    vals=trace_coefficient(A,s,phi,18,h,k,m,clip)
                    need(abs(vals[0]-vals[-1])>.000001,vals)
                    need(vals[-1]>=-1.e-12)
                    tests+=1
    # Constant translation without reversing: a sum of small
    # differences can drift, even with a true unitary action.
    m=200
    need((1-cos(.4))**2>500*m**2*(1-cos(.4/m))**2)
    print(tests,"full/orbit-compressed moment checks; drift and vacuum foils")


def sphere():
    # Verify exact angular moments on cyclic orbits and the failure
    # of a radial cosine as a first-order distance.
    for m in (9,13,25):
        v=np.arange(m)*2*pi/m
        for p in (1,2,3,4):
            C=factorial(2*p)/4**p/factorial(p)**2
            for t in (0.,.01,.7,3.1):
                x=np.mean((np.cos(v+t)-np.cos(v))**(2*p))
                need(abs(x-C*(2-2*cos(t))**p)<2.e-12)
    t=.001
    need(2-2*cos(t)>10**6*(1-cos(t))**2)
    print("48 angular polynomials and a radial test passed")


if __name__=="__main__":
    split_skew()
    rotations()
    sphere()
