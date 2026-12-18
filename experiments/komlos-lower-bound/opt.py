import numpy as np, itertools, sys, time
def patterns(n):
    # all x in {±1}^n with x[0]=+1
    P = np.array(list(itertools.product([1,-1], repeat=n-1)), dtype=float).reshape(-1, n-1)
    return np.hstack([np.ones((P.shape[0],1)), P]).T  # n x P
def disc(A, X):
    return np.abs(A @ X).max(axis=0).min()
def normalize(A):
    return A / np.maximum(np.linalg.norm(A, axis=0, keepdims=True), 1e-12)
def optimize(n, m, iters=4000, seed=0, A0=None):
    rng = np.random.default_rng(seed)
    X = patterns(n)
    A = normalize(rng.standard_normal((m, n)) if A0 is None else A0.copy())
    best = disc(A, X); bestA = A.copy()
    lr = 0.05
    for it in range(iters):
        frac = it/iters
        t1 = 0.3*(1-frac)+0.01; t2 = 0.3*(1-frac)+0.005; eps=1e-3
        V = A @ X
        a = np.sqrt(V*V+eps*eps)
        z = a/t1; z -= z.max(axis=0, keepdims=True)
        p = np.exp(z); p /= p.sum(axis=0, keepdims=True)
        h = t1*np.log(np.exp(a/t1 - (a/t1).max(axis=0,keepdims=True)).sum(axis=0)) + a.max(axis=0)
        zz = -h/t2; zz -= zz.max()
        w = np.exp(zz); w /= w.sum()
        G = (w[None,:]*p*V/a) @ X.T
        # project gradient to tangent of column spheres
        G -= A * (A*G).sum(axis=0, keepdims=True)
        A = normalize(A + lr*G/ (np.linalg.norm(G)+1e-12) * (1-frac*0.9))
        if it % 50 == 0 or it == iters-1:
            d = disc(A, X)
            if d > best: best, bestA = d, A.copy()
    return best, bestA
if __name__ == "__main__":
    n = int(sys.argv[1]); m = int(sys.argv[2]); R = int(sys.argv[3])
    res = []
    t=time.time()
    for s in range(R):
        b, A = optimize(n, m, seed=s)
        res.append(b)
    print(n, m, "best %.5f"%max(res), "median %.4f"%np.median(res), "time %.1f"%(time.time()-t))
