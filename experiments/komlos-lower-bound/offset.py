import numpy as np, itertools, sys
from scipy.optimize import minimize
# gadget: rows c have offset alpha_c * v (column 0, always +1, sum alpha^2<=1) plus G_c . z
def allpats(t): return np.array(list(itertools.product([1,-1], repeat=t)), dtype=float).T
def mk(t, v):
    Z = allpats(t); Z = np.vstack([v*np.ones((1,Z.shape[1])), Z]); return Z
def val(B, Z): return (B @ Z).max(axis=0).min()
def normalize(B): return B / np.maximum(np.linalg.norm(B, axis=0, keepdims=True), 1e-12)
def solve_assign(B, Z, assign):
    p, t = B.shape; P = Z.shape[1]
    J = np.zeros((P, p*t+1))
    for k in range(P):
        c = assign[k]; J[k, c*t:(c+1)*t] = Z[:,k]; J[k,-1] = -1
    def cn(v): return 1 - (v[:-1].reshape(p,t)**2).sum(axis=0)
    def cj(v):
        M = v[:-1].reshape(p,t); out = np.zeros((t, p*t+1))
        for c in range(p):
            for j in range(t): out[j, c*t+j] = -2*M[c,j]
        return out
    cons=[{'type':'ineq','fun':lambda v: J@v,'jac':lambda v: J},{'type':'ineq','fun':cn,'jac':cj}]
    v0 = np.concatenate([B.ravel(),[val(B,Z)]])
    r = minimize(lambda v:-v[-1], v0, jac=lambda v: -np.eye(len(v))[-1], constraints=cons, method='SLSQP', options={'maxiter':500,'ftol':1e-13})
    return normalize(r.x[:-1].reshape(p,t))
def local(B, Z, rounds=40):
    best = val(B,Z); bestB = B
    for _ in range(rounds):
        a = (B@Z).argmax(axis=0); B2 = solve_assign(B, Z, a); v = val(B2, Z)
        if v <= best+1e-11: break
        best, bestB, B = v, B2, B2
    return best, bestB
if __name__ == "__main__":
    v = 1+np.sqrt(2)
    p=int(sys.argv[1]); t=int(sys.argv[2]); R=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
    Z = mk(t, v); rng=np.random.default_rng(seed); bb=-9
    for s in range(R):
        B = normalize(rng.standard_normal((p,t+1))); B[:,0]=np.abs(B[:,0]); B=normalize(B)
        b,B = local(B,Z)
        for k in range(8):
            B3 = normalize(B+0.15*rng.standard_normal(B.shape)); b3,B3=local(B3,Z)
            if b3>b: b,B=b3,B3
        if b>bb: bb,BB=b,B
    np.set_printoptions(precision=4,suppress=True)
    print(f"p={p} t={t} value={bb:.6f} v={v:.6f} gain={bb-v:+.2e}", flush=True)
    np.save(f'./o_{p}_{t}.npy',BB)
