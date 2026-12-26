"""Exact tests for disjoint-link commutators, four-step returns and conditional damping."""
from fractions import Fraction as R
from itertools import product,combinations
from functools import lru_cache
from math import prod
from frame import d,basis
import numpy as np

def words():
    # A chain of three faces with candidate links 1, 5, 8 (one per face).
    plaquettes=[(1,2,-3,-4), (5,6,-7,-2), (8,9,-10,-6)]
    f=(1,2,5,6,8,9,10,3,-5)
    X=[(i,a) for i in range(10) for a in basis]
    V=[tuple(R(q,2) for q in a) for a in list(product((-1,1),repeat=4))[:10]]
    @lru_cache(None)
    def F(lst):return d(f,V,lst)
    @lru_cache(None)
    def S(lst):return sum(d(p,V,lst) for p in plaquettes)
    n=0; nonzero=0
    for A in ((0,4),(4,7),(0,7),(0,4,7)):
        k=len(A)
        for cols in product(basis,repeat=k):
            I=tuple(zip(A,cols))
            # The scalar laplacian commutes with each part; test the drift term.
            hx=-sum(S((j,))*F((j,)+I) for j in X)
            xh=0
            for m in product((False,True),repeat=k):
                a=tuple(i for i,b in zip(I,m) if b)
                c=tuple(i for i,b in zip(I,m) if not b)
                for j in X:
                    w=S(a+(j,))
                    if w: xh-=w*F(c+(j,))
            rhs=0
            for l,i in enumerate(I):
                for j in X:
                    w=S((j,i))
                    if w:rhs+=w*F((j,)+I[:l]+I[l+1:])
            assert hx-xh==rhs
            n+=1;nonzero+=int(rhs!=0)
    return n,nonzero

def psd(A):
    # Real symmetric 3 by 3 integer matrix with small entries.
    assert np.array_equal(A,A.T)
    a,b,c=A[0];d,e=A[1,1:];f=A[2,2]
    return min(a,d,f,a*d-b*b,a*f-c*c,d*f-e*e,a*d*f+2*b*c*e-a*e*e-b*b*f-c*c*d)>=0

def returns(n):
    # Deterministic signed permutation adjoints from unit quaternions.
    sites=list(product(range(3),repeat=n));idx={x:i for i,x in enumerate(sites)}
    N=len(sites); Q=np.eye(3,dtype=np.int64)
    A=np.zeros((N,N),np.int64)
    U=np.zeros((3*N,3*N),np.int64)
    def shift(x,j,h):
        return tuple(a+(i==j)*h for i,a in enumerate(x))
    def block(a,b):return U[3*a:3*a+3,3*b:3*b+3]
    for x in sites:
        i=idx[x]
        for j in range(n):
            if x[j]==2:continue
            k=idx[shift(x,j,1)]
            A[i,k]=A[k,i]=1
            g=np.roll(Q,(5*i+j*j+i*j)%3,axis=0)
            if (k+i*i)%2:g[[0,1]]*=-1
            if (i*11+3*j*j)%5==3:g[[1,2]]*=-1
            block(i,k)[:]=g
            block(k,i)[:]=g.T
    D=np.linalg.matrix_power(A,4)
    H=np.linalg.matrix_power(U,4)
    strict=0
    for x,i in idx.items():
        def move(x,j):return shift(x,j,1 if x[j]<2 else -1)
        def loop(j):
            path=[x,move(x,0),move(move(x,0),j),move(x,j),x]
            g=Q
            for u,v in zip(path,path[1:]):g=g@block(idx[u],idx[v])
            return g
        L=[Q-loop(j) for j in (1,2)]
        loss=sum(a.T@a for a in L)
        B=H[3*i:3*i+3,3*i:3*i+3]
        assert psd(B) and psd(4*(D[i,i]*Q-B)-loss)
        strict+=int(psd(loss-Q))
    return N,strict

def holds():
    count=0
    for p,delta,a in product([R(1,2),R(2,3),R(4,5)],[R(1,20),R(1,3),R(1)],[R(1,7),R(1)]):
        for x,y in product(range(-5,6),repeat=2):
            N=p*x*x+(1-p)*y*y
            V=N-(p*x+(1-p)*y)**2
            W=p*x*x
            assert N<=5*V+4*W
            assert N-delta*a*W <= (1-a*delta/10)*(N+delta*V)
            count+=1
    return count
if __name__=='__main__':
    print('commutators (tests,nonzero)',words())
    print('four-step (sites,strict)',returns(3),returns(4))
    print('hold cases',holds())
