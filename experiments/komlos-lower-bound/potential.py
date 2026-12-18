import numpy as np, itertools, random, sys
from scipy.optimize import minimize
c = 1+np.sqrt(2)
def covers(t, P):
    pts = list(itertools.product([1,-1], repeat=t))
    for x in pts:
        if not any(all(cb==0 or cb==xb for cb,xb in zip(cub,x)) for cub in P): return False
    return True
def minimal(t, P):
    # greedily drop redundant rows
    P = list(P); random.shuffle(P)
    i = 0
    while i < len(P):
        Q = P[:i]+P[i+1:]
        if covers(t, Q): P = Q
        else: i += 1
    return P
def Phi_terms(P, t):
    return [ [r for r,cub in enumerate(P) if cub[j]!=0] for j in range(t)]
def objective(q, R, cc):
    return sum(np.linalg.norm(q[Rj]) for Rj in R if Rj) + cc*np.linalg.norm(q)
def minobj(P, t, cc, restarts=6):
    R = Phi_terms(P, t); p = len(P); best = 1e9; bq=None
    for s in range(restarts):
        x0 = np.random.dirichlet(np.ones(p))
        cons = [{'type':'eq','fun':lambda q: q.sum()-1}]
        r = minimize(lambda q: objective(np.maximum(q,0), R, cc), x0, bounds=[(0,1)]*p, constraints=cons, method='SLSQP', options={'maxiter':300})
        v = objective(np.maximum(r.x,0)/max(r.x.sum(),1e-12), R, cc)
        if v < best: best, bq = v, r.x
    return best, bq
def random_cover(t, rng):
    # random subcubes until covering, then minimalize
    P = []
    while not covers(t, P):
        s = rng.randint(1, t)
        S = rng.sample(range(t), s)
        cub = [0]*t
        for j in S: cub[j] = rng.choice([1,-1])
        P.append(tuple(cub))
    return minimal(t, P)
if __name__ == "__main__":
    t = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
    random.seed(int(sys.argv[3])); np.random.seed(int(sys.argv[3]))
    worst = -1
    for i in range(N):
        P = random_cover(t, rng)
        v, q = minobj(P, t, c)
        val, _ = minobj(P, t, 0.0)
        if v > worst:
            worst = v; print(f"cover#{i} p={len(P)} min(Phi+c|q|)={v:.5f} (<=c={c:.5f}?) val={val:.5f} bound c(1-1/sqrt p)={c*(1-1/np.sqrt(len(P))):.5f}", flush=True)
