"""Deterministic diagnostics for broad SU(2) winding lines.

Uses NumPy. These synthetic link configurations test formulas only.
They are not Wilson samples and are not numerical estimates of a gap.
"""
from itertools import product
from math import cos, sin, comb
import numpy as np

rng = np.random.default_rng(80846)

def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)

def star(a):
    return a.swapaxes(-1,-2).conj()

def su(q):
    q = q / np.linalg.norm(q,axis=-1,keepdims=True)
    a = q[...,0]+1j*q[...,1]
    b = q[...,2]+1j*q[...,3]
    return np.stack((a,b,-b.conj(),a.conj()),axis=-1).reshape(q.shape[:-1]+(2,2))

def gauge(U, V):
    return np.stack([V@U[k]@star(np.roll(V,-1,axis=k)) for k in range(3)])

def step(U, a, axis, offset):
    W=np.eye(2,dtype=complex)
    b=list(a)
    for _ in range(abs(offset)):
        if offset>0:
            W=W@U[axis][tuple(b)]
        b[axis]=(b[axis]+int(np.sign(offset)))%U.shape[axis+1]
        if offset<0:
            W=W@star(U[axis][tuple(b)])
    return W,tuple(b)

def block(U,x,length,width,sign):
    offsets=list(product(range(width),repeat=2))
    d=len(offsets)
    A=np.zeros((d,2,d,2),complex)
    for i,(a,b) in enumerate(offsets):
        for j,(c,e) in enumerate(offsets):
            for r in range(1,length):
                p=(x,a,b)
                W=np.eye(2)
                for ax,inc in [(0,sign*r),(1,c-a),(2,e-b),(0,sign*(length-r))]:
                    v,p=step(U,p,ax,inc)
                    W=W@v
                check(p==((x+sign*length)%U.shape[1],c,e))
                A[i,:,j,:]+=W/(d*(length-1))
    return A.reshape(2*d,2*d)

def norm(a):
    # Quaternion Hilbert-Schmidt norm.
    return np.linalg.norm(a)/np.sqrt(2)

def inner(a,b):
    return np.vdot(a,b).real/2

def projector(B,p):
    if p is None:
        w,v=np.linalg.eigh(B)
        check(w[-2]>.5 and w[-3]<.5)
        return [v[:,-2:]@star(v[:,-2:])]
    E=4*(B-B@B)
    P=[B]
    T=B-np.eye(len(B))/2
    for j in range(1,p+1):
        T=T@E
        P.append(T*(comb(2*j,j)/4**j))
    return P

def conv(P,Q,k):
    return sum(P[i]@Q[k-i] for i in range(k+1))

def polar(G,p):
    if p is None:
        return G[0]/norm(G[0])
    # Q=(1-s+s tr(G(s)G(s)^*))^{-1/2}, computed as a formal series.
    S=[1.]
    Q=[1.]
    for k in range(1,p+1):
        S.append(sum(inner(G[j],G[k-1-j]) for j in range(k)) - int(k==1))
        Q.append(-sum((2*k-j)*S[j]*Q[k-j] for j in range(1,k+1))/(2*k))
    return sum(G[j]*sum(Q[:p-j+1]) for j in range(p+1))

def chain(As,p):
    Ps=[projector(A@star(A),p) for A in As]
    Ps.append(projector(star(As[-1])@As[-1],p))
    Y=np.eye(len(As[0]))
    for j,A in enumerate(As):
        H=[B@A for B in Ps[j]]
        G=[conv(H,Ps[j+1],k) for k in range(len(H))]
        Y=Y@polar(G,p)
    return Y

def lines(U,m):
    L=U.shape[1]
    check(L%(2*m)==0)
    return [[block(U,(sign*i)%L,m,m,sign)
             for i in range(0,L//2,m)] for sign in [1,-1]]

def line(pair,p):
    return inner(chain(pair[0],p),chain(pair[1],p))

def geometry(L=12,m=3):
    theta=.739
    U=np.broadcast_to(np.eye(2,dtype=complex),(3,L,m,m,2,2)).copy()
    U[0]=su(np.array([cos(theta/L),sin(theta/L),0.,0.]))
    V=su(rng.normal(size=(L,m,m,4)))
    flat=lines(gauge(U,V),m)
    for p in [None,0,1,4]:
        check(abs(line(flat,p)-cos(theta))<2.e-12)
    increments=rng.normal(size=(3,L,m,m,4))*.022
    increments[...,0]=1.
    U=su(increments)@U
    plain=lines(U,m)
    curved=gauge(U,V)
    variants=[lines(curved,m)]
    for ax in range(3):
        cut=curved.copy()
        cut[ax][tuple(1 if j==ax else slice(None) for j in range(3))]*=-1
        variants.append(lines(cut,m))
    exact=line(plain,None)
    check(abs(exact)<1)
    errs=[]
    for p in [None,0,1,2,3,5,8]:
        v=line(plain,p)
        for S,sign in zip(variants,(1,-1,1,1),strict=True):
            check(abs(line(S,p)-sign*v)<4.e-12)
        if p is not None:
            errs.append(abs(v-exact))
    check(errs[-1]<1.e-9 and errs[0]>.001)
    print("flat, gauge covariance, all three center flips passed")
    print("line approximation errors",*(format(t,'.3g') for t in errs))
    # Long products expose both a bare contraction and a nonlinear failure
    # if the spectral filter is applied where the rank-one condition fails.
    A=plain[0][0]
    repeated=[A,star(A)]*100
    raw=norm(np.linalg.matrix_power(A@star(A),100))
    truncated=norm(chain(repeated,6))
    check(abs(truncated-1)>1.e-6)
    repaired=norm(chain(repeated,12))
    check(raw<.9 and abs(repaired-1)<1.e-8,raw,repaired)
    print("200 slabs, raw, order 6 and order 12",format(raw,'.8g'),format(truncated,'.10g'),format(repaired,'.8g'))
    B=np.eye(4)*.5
    check(np.linalg.norm(4*(B-B@B)-np.eye(4))<1.e-14)
    check(all(np.allclose(S,0) for S in projector(B,6)[1:]))
    # A pair of identical endpoint modes is undecidable by this filter.
    check(np.linalg.matrix_rank(projector(B,0)[0])==4)

if __name__=='__main__':
    geometry()
