import sys, numpy as np, itertools, time
sys.path.insert(0,'.')
import typed as T, mitm
M=np.load('M_f0_b12_v3.npy'); n=len(M); v=3; k=12
assert (M@M.T==n*np.eye(n,dtype=int)).all() and ((M+M.T)==2*np.eye(n,dtype=int)).all()
keys=[(i,j) for i in range(k) for j in range(i,k)]
for name,typ in [("all type-1",1),("all type-2",2),("diag1-off2",None),("diag2-off1",-1)]:
    tt={}
    for (i,j) in keys:
        if typ in (1,2): tt[(i,j)]=typ
        elif typ is None: tt[(i,j)]=1 if i==j else 2
        else: tt[(i,j)]=2 if i==j else 1
    Phi=T.param(v,k,tt); S=M-np.eye(n,dtype=int); p=Phi.shape[1]; E=Phi.T.reshape(p,n,n)
    C=(np.einsum('ij,pjk->pik',S,E)+np.einsum('pij,jk->pik',E,S)).reshape(p,-1).T
    pivc,free,X,D=mitm.exact_null(C); d=len(free)
    msg=f"{name}: params {p} nullspace dim {d}"
    if d<=40:
        t=time.time(); sols,_=mitm.search(M,Phi); msg+=f" partners {len(sols) if sols else 0} ({time.time()-t:.0f}s)"
        if sols: np.save(f"AMICABLE36_{name.replace(' ','_')}.npy",np.stack([M,sols[0]]))
    print(msg,flush=True)
