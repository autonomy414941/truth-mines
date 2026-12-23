"""Affine closure of SQG at a stagnation point.
M = F^{-T}, k_i = M kappa_i, Q = sum b_i k_i k_i^T/|k_i|, M' = Q J M (det M = 1).
Checks: (1) det conserved, (2) sum b_i|k_i| conserved, (3) d/dt|M|_F <= sum |b_i||kappa_i| pointwise,
(4) hybrid with ambient trace-free A0(t): |M| <= exp(int|A0|)(|M0| + int sum|b||kappa|)."""
import numpy as np
from scipy.integrate import solve_ivp
J = np.array([[0.,-1.],[1.,0.]])
rng = np.random.default_rng(1)
def rhs(t, y, b, kap, A0):
    M = y.reshape(2,2); k = kap @ M.T
    n = np.linalg.norm(k, axis=1)
    Q = (k*(b/n)[:,None]).T @ k
    return ((Q@J - (A0(t).T if A0 else 0*J)) @ M).ravel()
worst = -np.inf; det_err = 0; E_err = 0; hyb = -np.inf; maxgrow = 0
for trial in range(150):
    m = rng.integers(1, 9)
    kap = rng.normal(size=(m,2)) * np.exp(rng.normal(size=(m,1))*1.5)
    b = rng.normal(size=m) * np.exp(rng.normal(size=m))
    C = np.sum(np.abs(b)*np.linalg.norm(kap,axis=1)); T = 30.0/C
    s = solve_ivp(rhs, (0,T), np.eye(2).ravel(), args=(b,kap,None), rtol=1e-10, atol=1e-12, dense_output=True)
    Ms = s.y.T.reshape(-1,2,2); nrm = np.linalg.norm(Ms, axis=(1,2))
    det_err = max(det_err, np.max(np.abs(np.linalg.det(Ms)-1)))
    E = [np.sum(b*np.linalg.norm(kap@M.T,axis=1)) for M in Ms]; E_err = max(E_err, np.ptp(E)/C)
    for t,M in zip(s.t, Ms):
        d = rhs(t, M.ravel(), b, kap, None).reshape(2,2)
        worst = max(worst, np.sum(d*M)/np.linalg.norm(M)/C)
    maxgrow = max(maxgrow, np.max((nrm-nrm[0])/(C*np.maximum(s.t,1e-300))) if len(nrm)>1 else 0)
    w = rng.normal(size=3); a = C*0.3
    A0 = lambda t: a*np.array([[np.cos(w[0]*C*t), np.sin(w[1]*C*t)],[np.cos(w[2]*C*t), -np.cos(w[0]*C*t)]])
    s2 = solve_ivp(rhs, (0,10/C), np.eye(2).ravel(), args=(b,kap,A0), rtol=1e-9, atol=1e-11)
    ts = np.linspace(0,10/C,2000); g = np.array([np.linalg.norm(A0(t),2) for t in ts])
    I = np.concatenate([[0],np.cumsum((g[1:]+g[:-1])/2*np.diff(ts))])
    n2 = np.linalg.norm(s2.y.T.reshape(-1,2,2),axis=(1,2))
    bound = np.exp(np.interp(s2.t,ts,I))*(np.sqrt(2)+C*s2.t)
    hyb = max(hyb, np.max(n2/bound))
print(f"det error           {det_err:.2e}")
print(f"energy drift / C    {E_err:.2e}")
print(f"max (d|M|/dt)/C     {worst:.6f}   (claim: <= 1)")
print(f"max (|M|-|M0|)/(Ct) {maxgrow:.6f}   (claim: <= 1)")
print(f"max hybrid ratio    {hyb:.6f}   (claim: <= 1)")
