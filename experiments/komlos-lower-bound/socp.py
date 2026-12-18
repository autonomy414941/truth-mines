import numpy as np, itertools, sys
from scipy.optimize import minimize
def allpats(t):
    return np.array(list(itertools.product([1,-1], repeat=t)), dtype=float).T
def val(B, Z): return (B @ Z).max(axis=0).min()
def normalize(B): return B / np.maximum(np.linalg.norm(B, axis=0, keepdims=True), 1e-12)
def solve_assign(B, Z, assign):
    p, t = B.shape
    def f(v): return -v[-1]
    def gf(v):
        g = np.zeros_like(v); g[-1] = -1; return g
    # constraints: B_{a(z)} . z - gamma >= 0 ; 1 - sum_c B_cj^2 >= 0
    P = Z.shape[1]
    Jlin = np.zeros((P, p*t+1))
    for k in range(P):
        c = assign[k]; Jlin[k, c*t:(c+1)*t] = Z[:,k]; Jlin[k,-1] = -1
    cons = [{'type':'ineq', 'fun': lambda v: Jlin @ v, 'jac': lambda v: Jlin},
            {'type':'ineq', 'fun': lambda v: 1 - (v[:-1].reshape(p,t)**2).sum(axis=0),
             'jac': lambda v: np.hstack([-2*np.concatenate([np.diag(v[:-1].reshape(p,t)[c]) for c in range(p)],axis=1), np.zeros((t,1))])}]
    v0 = np.concatenate([B.ravel(), [min(0, val(B,Z))]])
    r = minimize(f, v0, jac=gf, constraints=cons, method='SLSQP', options={'maxiter':500,'ftol':1e-12})
    return normalize(r.x[:-1].reshape(p,t))
def local(B, Z, rounds=30):
    best = val(B,Z); bestB=B
    for _ in range(rounds):
        assign = (B @ Z).argmax(axis=0)
        B2 = solve_assign(B, Z, assign)
        v = val(B2, Z)
        if v <= best + 1e-10: break
        best, bestB, B = v, B2, B2
    return best, bestB
if __name__ == "__main__":
    K = 1+np.sqrt(2)
    p = int(sys.argv[1]); t = int(sys.argv[2]); R = int(sys.argv[3])
    Z = allpats(t); rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 0)
    bb = -9
    for s in range(R):
        B = normalize(rng.standard_normal((p,t)))
        b, B = local(B, Z)
        # perturbation rounds
        for k in range(10):
            B3 = normalize(B + 0.15*rng.standard_normal(B.shape))
            b3, B3 = local(B3, Z)
            if b3 > b: b, B = b3, B3
        if b > bb: bb, BB = b, B
    thr = (1-1/np.sqrt(p))*K
    print(f"p={p} t={t} gamma={bb:.6f} thr={thr:.6f} fp={bb/(1-1/np.sqrt(p)):.6f}", flush=True)
    np.save(f'./s_{p}_{t}.npy', BB)
