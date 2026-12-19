import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); d=int(sys.argv[2])
def mats(v):
    X=(v[:d*d]+1j*v[d*d:2*d*d]).reshape(d,d); Y=(v[2*d*d:3*d*d]+1j*v[3*d*d:]).reshape(d,d)
    A=X@X.conj().T; B=Y@Y.conj().T; return A/np.trace(A).real,B/np.trace(B).real
def parts(A,B):
    Z=A@B-B@A; N=Z.conj().T@Z
    return np.trace(Z.conj().T@A@Z@B).real, np.trace(A@B@N).real
def f(v):
    Q,R=parts(*mats(v)); return R/Q if Q>1e-14 else 0.0
best=None
for t in range(int(sys.argv[3])):
    v0=rng.normal(size=4*d*d)
    r=minimize(f,v0,method='L-BFGS-B',options={'maxiter':5000,'ftol':1e-15,'gtol':1e-12})
    if best is None or r.fun<best.fun: best=r
print('d',d,'min R/Q',repr(best.fun))
A,B=mats(best.x)
w,U=np.linalg.eigh(A); Bt=U.conj().T@B@U
np.set_printoptions(precision=5,suppress=True,linewidth=150)
print('eig A',w); print('eig B',np.linalg.eigvalsh(B)); print('B in A-basis abs',np.abs(Bt)); print('rank B', np.sum(np.linalg.eigvalsh(B)>1e-6))
