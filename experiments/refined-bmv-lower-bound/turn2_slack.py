import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); d=int(sys.argv[2])
def mats(v):
    X=(v[:d*d]+1j*v[d*d:2*d*d]).reshape(d,d); Y=(v[2*d*d:3*d*d]+1j*v[3*d*d:]).reshape(d,d)
    A=X@X.conj().T; B=Y@Y.conj().T; return A/np.trace(A).real,B/np.trace(B).real
def f(v):
    A,B=mats(v); Z=A@B-B@A; N=Z.conj().T@Z
    Q=np.trace(Z.conj().T@A@Z@B).real; R=np.trace(A@B@N).real
    return R/Q if Q>1e-14 else 0.0
best=0
for t in range(int(sys.argv[3])):
    v0=rng.normal(size=4*d*d)
    if t%2: # low rank B
        v0[2*d*d:]*= (rng.random(2*d*d)<0.4)
    r=minimize(f,v0,method='L-BFGS-B',options={'maxiter':3000})
    if r.fun<best: best=r.fun; print(t,'min R/Q',r.fun,flush=True)
