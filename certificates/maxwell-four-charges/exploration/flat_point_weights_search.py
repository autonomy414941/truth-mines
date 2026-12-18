# Positive five-charge order-4 flat points?  Unknowns: unit vectors u_j, log-weights a_j, c_j with
# alpha=e^a (q/r^2), gamma=e^c (q/r^4), beta=sqrt(alpha*gamma) (q/r^3).  Conditions: weighted dipole of
# alpha, quadrupole (harmonic part) of beta, octupole (harmonic part) of gamma all vanish.
import numpy as np, sys
from scipy.optimize import least_squares
n=int(sys.argv[2]) if len(sys.argv)>2 else 5
I=np.eye(3)
def eqs(v, signs):
    th=v[:n]; ph=v[n:2*n]; a=v[2*n:3*n]; c=v[3*n:4*n]
    U=np.stack([np.sin(th)*np.cos(ph),np.sin(th)*np.sin(ph),np.cos(th)],1)
    al=signs*np.exp(a); ga=signs*np.exp(c); be=signs*np.exp((a+c)/2)
    E1=(al[:,None]*U).sum(0)
    M2=np.einsum('j,ji,jk->ik',be,U,U); E2=(M2-np.trace(M2)/3*I)[np.triu_indices(3)]
    T=np.einsum('j,ji,jk,jl->ikl',ga,U,U,U); m=(ga[:,None]*U).sum(0)
    H=T-(np.einsum('i,kl->ikl',m,I)+np.einsum('k,il->ikl',m,I)+np.einsum('l,ik->ikl',m,I))/5
    # normalisation: fix total alpha weight scale
    norm=[np.abs(al).sum()-n]
    return np.concatenate([E1,E2,H.ravel(),norm])
rng=np.random.default_rng(int(sys.argv[1]))
patterns={'all+':np.ones(n)}
if n==5:
    patterns['4+1-']=np.array([1,1,1,1,-1.]); patterns['3+2-']=np.array([1,1,1,-1,-1.])
for name,sg in patterns.items():
    best=1e9; hits=0
    for t in range(400):
        v0=np.concatenate([np.arccos(rng.uniform(-1,1,n)),rng.uniform(0,2*np.pi,n),rng.normal(size=n),rng.normal(size=n)*2])
        r=least_squares(lambda v:eqs(v,sg),v0,xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=3000)
        res=np.linalg.norm(r.fun); best=min(best,res)
        if res<1e-10:
            hits+=1
            if hits<=2:
                v=r.x; al=np.exp(v[2*n:3*n]); ga=np.exp(v[3*n:4*n]); print(name,'hit: r_j =',np.round(np.sqrt(al/ga),4),'q_j =',np.round(sg*al**2/ga,4),flush=True)
    print(name,'n',n,'best residual %.2e'%best,'hits',hits,'/400',flush=True)
