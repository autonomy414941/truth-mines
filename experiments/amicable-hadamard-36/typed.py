import numpy as np, itertools, sys, time
import partner as P

def param(v,k,typing):
    """typing: dict with keys (i,j) i<=j -> 1 (circulant) or 2 (back-circulant). Returns Phi (n*n x p) 0/±1 int."""
    n=k*v; cols=[]
    for i in range(k):
        for j in range(i,k):
            t=typing[(i,j)]
            if i==j and t==1:
                # symmetric circulant: x(t)=x(-t)
                reps=sorted({min(s,(-s)%v) for s in range(v)})
                for r in reps:
                    E=np.zeros((n,n),int)
                    for g in range(v):
                        for h in range(v):
                            if (h-g)%v in (r,(-r)%v): E[i*v+g,j*v+h]=1
                    cols.append(E.ravel())
            else:
                for r in range(v):
                    E=np.zeros((n,n),int)
                    for g in range(v):
                        for h in range(v):
                            idx=(h-g)%v if t==1 else (g+h)%v
                            if idx==r:
                                E[i*v+g,j*v+h]=1
                                E[j*v+h,i*v+g]=1
                    cols.append(E.ravel())
    return np.array(cols).T

def nullspace(C,tol=1e-9):
    u,s,vt=np.linalg.svd(C.astype(float))
    r=int((s>tol*max(1,s[0])).sum())
    return vt[r:].T  # p x d

def enumerate_pm1(Phi,B,n,M,maxd=26):
    p,d=B.shape
    if d==0: return []
    if d>maxd: return None
    # choose pivot rows of B (parameters) giving invertible dxd
    # greedy via QR with pivoting
    import scipy.linalg as sl
    q,r,piv=sl.qr(B.T,pivoting=True)
    pv=piv[:d]; Bp=B[pv]
    if abs(np.linalg.det(Bp))<1e-9: return None
    X=B@np.linalg.inv(Bp)   # p x d : param = X @ (values at pivots)
    sols=[]
    chunk=1<<min(d,18)
    for start in range(0,1<<d,chunk):
        idx=np.arange(start,min(start+chunk,1<<d))
        V=1-2*((idx[:,None]>>np.arange(d))&1)   # m x d
        Pm=V@X.T
        ok=np.all(np.abs(np.abs(Pm)-1)<1e-6,axis=1)
        for row in Pm[ok]:
            par=np.rint(row).astype(int)
            N=(Phi@par).reshape(n,n)
            if (N@N.T==n*np.eye(n,dtype=int)).all() and ((M@N.T)==(M@N.T).T).all() and (N==N.T).all():
                sols.append(N)
    return sols

def try_M(M,v,k=4,typings=None,maxd=26,verbose=False):
    n=len(M); S=M-np.eye(n,dtype=int)
    keys=[(i,j) for i in range(k) for j in range(i,k)]
    stats={}
    for tt in (typings or itertools.product([1,2],repeat=len(keys))):
        typing=dict(zip(keys,tt))
        Phi=param(v,k,typing)
        # L(N)=SN+NS for each basis element
        C=np.array([ (S@E.reshape(n,n)+E.reshape(n,n)@S).ravel() for E in Phi.T]).T
        B=nullspace(C)
        d=B.shape[1]
        res=enumerate_pm1(Phi,B,n,M,maxd)
        stats[tt]=(d, None if res is None else len(res))
        if res: return tt,res[0],stats
    return None,None,stats
