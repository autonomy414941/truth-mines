import numpy as np, itertools, sys, time
def allpats(t):
    return np.array(list(itertools.product([1,-1], repeat=t)), dtype=float).T  # t x 2^t
def val(B, Z):
    return (B @ Z).max(axis=0).min()
def normalize(B):
    return B / np.maximum(np.linalg.norm(B, axis=0, keepdims=True), 1e-12)
def optimize(p, t, iters=5000, seed=0):
    rng = np.random.default_rng(seed)
    Z = allpats(t)
    B = normalize(rng.standard_normal((p, t)))
    best = val(B, Z); bestB = B.copy()
    for it in range(iters):
        frac = it/iters
        t1 = 0.3*(1-frac)+0.005; t2 = 0.3*(1-frac)+0.003
        V = B @ Z
        z = V/t1; z -= z.max(axis=0, keepdims=True)
        P = np.exp(z); P /= P.sum(axis=0, keepdims=True)
        h = (P*V).sum(axis=0)
        zz = -h/t2; zz -= zz.max(); w = np.exp(zz); w /= w.sum()
        G = (w[None,:]*P) @ Z.T
        G -= B * (B*G).sum(axis=0, keepdims=True)
        B = normalize(B + 0.05*(1-0.9*frac)*G/(np.linalg.norm(G)+1e-12))
        if it % 25 == 0:
            d = val(B, Z)
            if d > best: best, bestB = d, B.copy()
    return best, bestB
if __name__ == "__main__":
    K = 1+np.sqrt(2)
    for p in map(int, sys.argv[1].split(',')):
        for t in map(int, sys.argv[2].split(',')):
            R = int(sys.argv[3]); bb=-1
            for s in range(R):
                b, B = optimize(p, t, seed=s)
                if b > bb: bb, BB = b, B
            thr = (1-1/np.sqrt(p))*K
            print(f"p={p} t={t} gamma={bb:.5f} threshold={thr:.5f} fixedpoint={bb/(1-1/np.sqrt(p)):.5f}", flush=True)
            np.save(f'./g_{p}_{t}.npy', BB)
