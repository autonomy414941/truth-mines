import numpy as np, sys
from turn2_trop import *
rng=np.random.default_rng(int(sys.argv[1])); d=int(sys.argv[2]); n=int(sys.argv[3]); m=int(sys.argv[4]); T=int(sys.argv[5])
def givens(d):
    O=np.eye(d,dtype=complex)
    for _ in range(rng.integers(1,2*d)):
        i,j=rng.choice(d,2,replace=False); th=rng.uniform(0,np.pi/2); ph=rng.uniform(0,2*np.pi)
        G=np.eye(d,dtype=complex); G[i,i]=np.cos(th); G[j,j]=np.cos(th); G[i,j]=-np.sin(th)*np.exp(1j*ph); G[j,i]=np.sin(th)*np.exp(-1j*ph)
        O=O@G
        if rng.random()<0.3: O=O[:,rng.permutation(d)]
    return O
best=-1e9
for t in range(T):
    O=givens(d); adj=np.abs(O)>1e-9
    al=rng.integers(0,6,d).astype(float); be=rng.integers(0,6,d).astype(float)
    if rng.random()<0.5: al=rng.uniform(0,5,d); be=rng.uniform(0,5,d)
    km,arg=kappa_min(n,m,al,be,adj); lm=lam_min(n,m,al,be,O)
    gap=km-lm
    if gap>best: best=gap; print(t,'gap',gap,'kmin',km,'lmin',lm,arg,al,be,np.round(np.abs(O),3).tolist(),flush=True)
print('best',best)
