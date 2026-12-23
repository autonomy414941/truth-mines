import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def solve(n, d, f, Y=4, time_limit=300, verbose=False):
    pts = list(itertools.product([0,1], repeat=n))
    N = len(pts)
    monos = [S for k in range(d+1) for S in itertools.combinations(range(n), k)]
    K = len(monos)
    # integer vars y(x) for |x| > d
    free_pts = [i for i,x in enumerate(pts) if sum(x) > d]
    yidx = {i:j for j,i in enumerate(free_pts)}
    M = len(free_pts)
    # variables: q (K), y (M), t (1)
    nv = K + M + 1
    A = lil_matrix((2*N, nv))
    lo = np.full(2*N, -np.inf); hi = np.zeros(2*N)
    for i,x in enumerate(pts):
        fx = f(x)
        # Q(x) - 2y(x) - t <= fx ;  -Q(x) + 2y(x) - t <= -fx
        for k,S in enumerate(monos):
            if all(x[j] for j in S):
                A[2*i, k] = 1.0; A[2*i+1, k] = -1.0
        if i in yidx:
            A[2*i, K+yidx[i]] = -2.0; A[2*i+1, K+yidx[i]] = 2.0
        A[2*i, nv-1] = -1.0; A[2*i+1, nv-1] = -1.0
        hi[2*i] = fx; hi[2*i+1] = -fx
    c = np.zeros(nv); c[-1] = 1.0
    integrality = np.zeros(nv); integrality[K:K+M] = 1
    lb = np.full(nv, -np.inf); ub = np.full(nv, np.inf)
    lb[K:K+M] = -Y; ub[K:K+M] = Y
    lb[-1] = 0; ub[-1] = 1.0
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integrality,
               bounds=Bounds(lb, ub), options={"time_limit": time_limit, "disp": verbose})
    return res, pts, monos, free_pts, K, M

def maj(n):
    return lambda x: 1 if 2*sum(x) >= n else 0   # ties accepted (halfMajority convention)
def exact(n, w):
    return lambda x: 1 if sum(x) == w else 0

if __name__ == "__main__":
    which = sys.argv[1]; n = int(sys.argv[2]); d = int(sys.argv[3]); Y = int(sys.argv[4]) if len(sys.argv)>4 else 4
    tl = float(sys.argv[5]) if len(sys.argv)>5 else 300
    f = maj(n) if which=="maj" else exact(n, n//2)
    t0=time.time()
    res, pts, monos, free_pts, K, M = solve(n,d,f,Y,tl)
    t = res.x[-1] if res.x is not None else None
    ys = res.x[K:K+M] if res.x is not None else []
    print(f"{which} n={n} d={d} Y={Y}: status={res.status} t*={t} torus_eps={None if t is None else t/2} "
          f"trivial={2.0**-(d+2)} ratio={None if t is None else (t/2)/2.0**-(d+2)} gap={getattr(res,'mip_gap',None)} "
          f"maxabs_y={max(abs(v) for v in ys) if len(ys) else 0} time={time.time()-t0:.1f}s")
