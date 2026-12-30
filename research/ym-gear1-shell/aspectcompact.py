"""Compress raw signed-hole estimates and compute a conditional tolerance.
Usage: python3 aspectcompact.py 3 [raw]. Raw is a read-only operation on the streams."""
import numpy as np,sys
from pathlib import Path
def steps(n):return (3,6)if n==3 else(4,8)
def name(n):return Path("pair%d.txt"%n)
def extract(n):
    rows=[]
    for d in [5,4]:
        for L in steps(n):
            for k in (0,1):
                if n==3:
                    H=np.loadtxt("calrows/cost3by%d"%L)[:,3].min()
                    f=Path("aspectagain")/f"d{d}L{L}k{k}"
                else:
                    directory=Path("aspect48")
                    H=min(np.loadtxt(directory/f"d0L{L}k{i}")[3]for i in(-1,0,1))
                    f=directory/f"d{d}L{L}k{k}"
                a=np.fromfile(f,dtype="<f8").reshape(L**(d-2),-1,4)[::1-2*k]
                N=a.shape[1]
                if N%40 or N<120 or not np.isfinite(a).all() or a.min()<=0:raise ArithmeticError(f)
                expected={(3,5):(6400,400),(3,4):(64000,12800),(2,5):(2560,120),(2,4):(32000,11200)}
                if N!=expected[n,d][steps(n).index(L)]:raise ArithmeticError(N)
                def holes(a):
                    t=a.mean(1)
                    return np.log(t[:,::2]/t[:,1::2])
                v=holes(a)
                def err(m):
                    z=a.reshape(len(a),m,-1,4).mean(2)/a.mean(1)[:,None,:]
                    return np.sqrt((z[:,:,0]-z[:,:,1]).var(1,ddof=1).sum()/m)
                rows.append([d,L,k,N,H,*v.sum(0),holes(a[:,:N//2])[:,0].sum(),
                     holes(a[:,N//2:])[:,0].sum(),*(err(m)for m in (2,4,5,10,20,40)),
                     *v[:,0].reshape(L,-1).sum(1),*([0.]*(8-L))])
    return np.array(rows)
def report(n):
    c=lambda x:x+2/np.pi**2*np.log1p(x)
    dc=lambda x:1+2/np.pi**2/(1+x)
    t=np.loadtxt(name(n)).reshape(2,2,2,-1)
    for i,d in enumerate([5,4]):
        q=t[i]
        if not (np.all(q[:,:,0]==d)and np.all(q[:,:,1].T==steps(n))and np.all(q[:,:,2]==[0,1])):raise ValueError()
        X=q[:,:,5:9]/q[:,:,4:5]
        small,big=X[:,:,0]
        delta=c(big[:,None])-c(small)
        gap=(1 if d==5 else -1)*(big[:,None]-small)
        se=dc(X.mean(1)[:,0,None])*np.linalg.norm(q[:,:,9:15]/q[:,:,4:5],axis=1)/2
        rho=np.sum(q[:,0,1]**(d-2)/q[:,0,4])
        if not gap.min()>0:print("signs split")
        print(d,"centers,raw,first and last halves",np.diff(c(X.mean(1)),axis=0))
        print("cross",delta,"SE",np.linalg.norm(se,axis=0))
        print("last groups",q[1,0,15:]-q[1,1,15:])
        for r in [0,.01,.025,.05]:
            a=gap.min()-r*(big.max()+small.max())
            print("calibration tolerance",r,"insertion tolerance",max(0.,np.tanh(a/(2*rho*(1+r)))))
if __name__=="__main__":
    n=int(sys.argv[1])
    if n not in(2,3):raise ValueError()
    if "raw" in sys.argv:
        tab=extract(n)
        if not name(n).exists():np.savetxt(name(n),tab,header="d L run samples H W Wraw Wfirst Wlast e2 e4 e5 e10 e20 e40 Wgrp1 ... Wgrp8")
        if not np.allclose(tab,np.loadtxt(name(n)),rtol=2e-12,atol=2e-11):raise ArithmeticError("summary mismatch")
        print("all input summaries matched")
    report(n)
