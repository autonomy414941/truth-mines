# Same as design.py but weights Q_j = floor + x_j^2 (bounded below relative to total) and progress output.
import numpy as np, sys
from numpy.polynomial import legendre as L
from scipy.optimize import least_squares
K=int(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3]); trials=int(sys.argv[4]); floor=float(sys.argv[5])
rng=np.random.default_rng(seed)
W={k: (lambda v: v/np.linalg.norm(v,axis=1)[:,None])(rng.normal(size=(2*k+3,3))) for k in range(1,K+1)}
def Pk(k,t): c=np.zeros(k+1); c[k]=1; return L.legval(t,c)
def eqs(v):
    B=v[:3*N].reshape(N,3); Q=floor+v[3*N:]**2; r=np.linalg.norm(B,axis=1); U=B/np.maximum(r,1e-12)[:,None]
    out=[(Q[:,None]*(r**k)[:,None]*Pk(k,U@W[k].T)).sum(0)/Q.sum() for k in range(1,K+1)]
    out.append([(Q*r**2).sum()/Q.sum()-1])
    return np.concatenate(out)
res_list=[]
for t in range(trials):
    v0=np.concatenate([rng.normal(size=3*N),rng.normal(size=N)])
    r=least_squares(eqs,v0,max_nfev=600)
    res_list.append(np.linalg.norm(r.fun))
    if (t+1)%20==0: print('K',K,'N',N,'floor',floor,'trials',t+1,'best residual %.3e'%min(res_list),'median %.3e'%np.median(res_list),flush=True)
