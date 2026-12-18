import numpy as np, itertools, time, sys
from fractions import Fraction as F
from math import lcm
import scipy.linalg as sl
import typed as T, partner as P

def exact_null(C):
    q,r,piv=sl.qr(C.T.astype(float),pivoting=True)
    rank=int((np.abs(np.diag(r))>1e-8).sum()); rows=C[piv[:rank]]
    A=[[F(int(x)) for x in row] for row in rows]; m=len(A); p=len(A[0]); pivc=[]; ri=0
    for c in range(p):
        pr=next((i for i in range(ri,m) if A[i][c]!=0),None)
        if pr is None: continue
        A[ri],A[pr]=A[pr],A[ri]; inv=1/A[ri][c]; A[ri]=[x*inv for x in A[ri]]
        for i in range(m):
            if i!=ri and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[ri])]
        pivc.append(c); ri+=1
        if ri==m: break
    free=[j for j in range(p) if j not in pivc]
    D=1
    for i in range(len(pivc)):
        for j in free: D=lcm(D,A[i][j].denominator)
    X=np.array([[int(-A[i][j]*D) for j in free] for i in range(len(pivc))],dtype=np.int64)
    return pivc,free,X,D

def pm1(d):
    idx=np.arange(1<<d); return (1-2*((idx[:,None]>>np.arange(d))&1)).astype(np.int64)

def search(M,Phi,J=5,maxsol=1):
    n=len(M); S=M-np.eye(n,dtype=int); p=Phi.shape[1]
    E=Phi.T.reshape(p,n,n)
    C=(np.einsum('ij,pjk->pik',S,E)+np.einsum('pij,jk->pik',E,S)).reshape(p,-1).T
    pivc,free,X,D=exact_null(C)
    d=len(free); h=d//2
    if len(pivc)==0: return None,d
    W1=pm1(h); W2=pm1(d-h)
    LA=W1@X[:,:h].T; LB=W2@X[:,h:].T
    J=min(J,len(pivc)); rows=list(range(J))
    off=int(max(np.abs(LA[:,rows]).max(),np.abs(LB[:,rows]).max())+D+1); base=2*off+1
    def key(V): 
        k=np.zeros(len(V),dtype=np.int64)
        for c in range(V.shape[1]): k=k*base+(V[:,c]+off)
        return k
    kl=key(LA[:,rows]); order=np.argsort(kl); kls=kl[order]
    sols=[]
    for s in itertools.product([1,-1],repeat=J):
        tgt=key(D*np.array(s)[None,:]-LB[:,rows])
        lo=np.searchsorted(kls,tgt,'left'); hi=np.searchsorted(kls,tgt,'right')
        js=np.nonzero(hi>lo)[0]
        for j in js:
            for ii in order[lo[j]:hi[j]]:
                tot=LA[ii]+LB[j]
                if np.all(np.abs(tot)==D):
                    par=np.zeros(p,dtype=np.int64); par[free[:h]]=W1[ii]; par[free[h:]]=W2[j]; par[pivc]=tot//D
                    N=(Phi@par).reshape(n,n)
                    if (N==N.T).all() and (N@N.T==n*np.eye(n,dtype=int)).all() and ((M@N.T)==(M@N.T).T).all():
                        sols.append(N)
                        if len(sols)>=maxsol: return sols,d
    return sols,d
