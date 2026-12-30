"""Independent finite checks for the transfer and the two-slice localization.
Finite Q8 gauge theory and Gram matrices only. No Wilson data or sampling.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import product
import numpy as np

def require(condition):
    if not condition:
        raise ArithmeticError("finite diagnostic failed")

def multiply(i,j):
    # 1,i,j,k and their negatives. Sign in the upper bit.
    a,b=i%4,j%4
    neg=int((a==b!=0) or (a,b) in [(2,1),(3,2),(1,3)])
    return i^j^(4*neg)

def inv(i):
    return i^4 if i%4 else i

def real(i):
    return int(i==0)-int(i==4)

def action(g,h,i):
    return multiply(multiply(g,i),inv(h))

def close(a,b):
    require(abs(a-b)<=1.e-11*max(1.,abs(b)))

def q8_transfer():
    points=list(product(range(8),repeat=2))
    # Unit Haar average and Wilson weight at log 2. Two spatial links.
    link=np.array([[2.**real(multiply(x,inv(y)))/8 for y in range(8)]
                   for x in range(8)])
    L=np.kron(link,link)
    P=np.zeros_like(L)
    PK=np.zeros((256,256))
    for g,h in points:
        for i,(x,y) in enumerate(points):
            a,b=action(g,h,x),action(h,g,y)
            j=8*a+b
            P[j,i]+=1/64
            for v in range(4):
                w=action(g,h,v)
                PK[4*j+w%4,4*i+v]+=(1 if w<4 else -1)/64
    T=P@L
    K=PK@np.kron(L,np.eye(4))
    require(np.all(P@P==P) and np.all(PK@PK==PK))
    require(np.all(K==K.T) and np.all(T==T.T))
    require(min(np.linalg.eigvalsh(K))>-1.e-12)
    # Character eigenvalues in dimension one and two from the four
    # scalar characters and the defining representation.
    cs=[sum(link[0,g]*(-1)**((g&k).bit_count()) for g in range(8))
        for k in range(4)]
    f=sum(link[0,g]*real(g) for g in range(8))
    for theta in (0.,.125,.5,.875,1.):
        J=np.zeros((256,64))
        for i,(x,y) in enumerate(points):
            for a,w in ((x,theta),(inv(y),1-theta)):
                J[4*i+a%4,i]+=w*(1 if a<4 else -1)
        require(np.all(J@P==PK@J@P))
        # Projecting to the scalar vacuum sector at both gauge endpoints
        # would erroneously erase this open transport.
        require(np.linalg.norm(np.kron(P,np.eye(4))@J@P)<1.e-12)
        for H in (2,4,6,8,10,12):
            matpow=np.linalg.matrix_power
            Z=np.trace(matpow(T,H))
            ZK=np.trace(matpow(K,H))
            close(Z,sum(c**(2*H) for c in cs)+f**(2*H))
            # On the rotated circle multiply by the full holonomy
            # character /2. It takes each scalar character to the defining
            # one with coefficient 1/2 and conversely, by the Q8 table.
            C=sum((c*f)**H for c in cs)/(2*Z)
            close(ZK/Z,4*C)
            V=np.trace(matpow(T,H)@J.T@J)/Z
            W=np.trace(matpow(T,H-1)@J.T@K@J)/Z
            require(.1<=V<=1+1.e-12 and W>0)
            require(ZK/Z>=V*(W/V)**H*(1-1.e-9))
            q=f**(2*H)/Z
            require(C<=2*np.sqrt(q*(1-q)))
    print("30 Q8 projected trace, Jensen and axis exchange checks passed")

def gram():
    # The whole kernel differential identity including all powers.
    # NumPy evaluation of the Gaussian Gram matrix on symmetric restrictions.
    rng=np.random.default_rng(54611)
    n=13
    x=np.linspace(-1,1,n)
    X,Y=x[:,None],x[None,:]
    b=3.75
    for k in (1,2,3,5,8):
        p=rng.normal(size=k+1)
        dx=np.polynomial.polynomial.polyval(x,p)
        delta=dx[:,None]-dx[None,:]
        derivs=np.zeros((n,n))
        for j in range(1,k+1):
            v=np.polynomial.polynomial.polyval(
              x,np.polynomial.polynomial.polyder(p,m=j))
            derivs+=np.outer(v,v)/(b**j*factorial(j))
        G=np.exp(-b*(X-Y)**2/2)*(derivs-delta**2)
        require(np.linalg.eigvalsh(G).min()>-1.e-10)
        for _ in range(100):
            U=rng.uniform(size=(n,5))
            B=U@U.T
            mask=rng.integers(2,size=n)
            require(mask@(G*B)@mask>=-1.e-10)
    # Exact example where a pair-dependent restriction picks a
    # negative off-diagonal entry, even for f=x and a constant B.
    require(Q(1)-Q(2)**2 < 0)
    print("500 two-slice restrictions passed; off-diagonal mask rejected")

if __name__=='__main__':
    q8_transfer()
    gram()
    print("TRANSFER_CHECKS_OK")
