import numpy as np, itertools, sys
from scipy.optimize import minimize
def pats(n):
    P = np.array(list(itertools.product([1,-1], repeat=n-1)), dtype=float).reshape(-1,n-1)
    return np.hstack([np.ones((P.shape[0],1)), P]).T
def val(A, X): return np.abs(A @ X).max(axis=0).min()
def normalize(A): return A / np.maximum(np.linalg.norm(A, axis=0, keepdims=True), 1e-12)
def solve_assign(A, X, assign, sgn):
    m, n = A.shape; P = X.shape[1]
    J = np.zeros((P, m*n+1))
    for k in range(P):
        c = assign[k]; J[k, c*n:(c+1)*n] = sgn[k]*X[:,k]; J[k,-1] = -1
    def cn(v): return 1 - (v[:-1].reshape(m,n)**2).sum(axis=0)
    def cj(v):
        M = v[:-1].reshape(m,n); out = np.zeros((n, m*n+1))
        for c in range(m):
            for j in range(n): out[j, c*n+j] = -2*M[c,j]
        return out
    cons = [{'type':'ineq','fun':lambda v: J@v,'jac':lambda v: J},{'type':'ineq','fun':cn,'jac':cj}]
    v0 = np.concatenate([A.ravel(), [0.0]])
    r = minimize(lambda v: -v[-1], v0, jac=lambda v: np.eye(len(v))[-1]*-1, constraints=cons, method='SLSQP', options={'maxiter':400,'ftol':1e-12})
    return normalize(r.x[:-1].reshape(m,n))
def local(A, X, rounds=30):
    best = val(A,X); bestA = A
    for _ in range(rounds):
        V = A @ X; a = np.abs(V).argmax(axis=0); s = np.sign(V[a, np.arange(X.shape[1])])
        A2 = solve_assign(A, X, a, s); v = val(A2, X)
        if v <= best+1e-10: break
        best, bestA, A = v, A2, A2
    return best, bestA
if __name__ == "__main__":
    n=int(sys.argv[1]); m=int(sys.argv[2]); R=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
    X = pats(n); rng = np.random.default_rng(seed); bb=-1
    for s in range(R):
        A = normalize(rng.standard_normal((m,n))); b, A = local(A, X)
        for k in range(8):
            A3 = normalize(A + 0.15*rng.standard_normal(A.shape)); b3, A3 = local(A3, X)
            if b3 > b: b, A = b3, A3
        if b > bb: bb, BA = b, A
    np.set_printoptions(precision=4, suppress=True, linewidth=160)
    print(f"n={n} m={m} K~{bb:.6f}"); np.save(f'./t_{n}_{m}.npy', BA)
    V = np.abs(BA@X); used = sorted(set(V.argmax(axis=0)))
    print(BA[used])
