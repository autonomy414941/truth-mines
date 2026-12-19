import numpy as np, sys
from scipy.optimize import least_squares
from turn2_feat import S3
N=int(sys.argv[1]); r=float(sys.argv[2]); J=int(sys.argv[3]); R=int(sys.argv[4])
g=r**(-np.arange(1,N+1.0))
I,Jx=np.tril_indices(N,-1)   # i>j : s=g[i]<t=g[j]
s=g[I]; t=g[Jx]
S=S3(s,t,1.0)
L0=(S-(t-s)*(1-s)*np.sqrt((s+4*t)*(s+4)))/S
Lc=((t-s)*(1-t)*np.sqrt((t+4*s)*(t+4)))/S
Rw=((1-s)*(1-t)*np.sqrt((1+4*s)*(1+4*t)))/S
D=I-Jx-1
def resid(v):
    c=v[:N]; F=v[N:N+J*N].reshape(J,N); H=v[N+J*N:].reshape(J,N)
    return L0-Lc*c[D]-Rw*(c[I]*c[Jx]+(F[:,I]*H[:,Jx]).sum(0))
rng=np.random.default_rng(1); best=None
for trial in range(R):
    v0=rng.normal(size=N+2*J*N)*0.5; v0[:N]=rng.uniform(0,1,N)
    sol=least_squares(resid,v0,xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=5000)
    if best is None or sol.cost<best.cost: best=sol
print(N,r,J,'max|res|',np.abs(best.fun).max())
v=best.x; c=v[:N]; F=v[N:N+J*N].reshape(J,N); H=v[N+J*N:].reshape(J,N)
np.set_printoptions(precision=4,suppress=True,linewidth=200)
print('c',c); print('F',F); print('H',H); print('F/H',F/H)
