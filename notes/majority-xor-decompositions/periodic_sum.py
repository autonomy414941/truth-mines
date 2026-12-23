# Symmetric "sum of periodic functions" torus representation of a threshold, optimal sup error (MILP).
# F(w) = c + beta*w + sum_p theta_p(w mod p); want dist(F(w) - thr(w)/2, Z) <= e for w=0..n.
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def solve(n, primes, h=None, slope=True, tl=120):
    if h is None: h = (n+1)//2
    idx = {}; k = 0
    for p in primes:
        for r in range(p):
            idx[(p,r)] = k; k += 1
    ic = k; k += 1
    ib = k; k += 1
    iz = k; k += n+1
    ie = k; k += 1
    A = lil_matrix((2*(n+1), k)); lo = []; hi = []
    for w in range(n+1):
        t = 0.5 if w >= h else 0.0
        for s,row in ((1,2*w),(-1,2*w+1)):
            for p in primes: A[row, idx[(p,w%p)]] = s
            A[row, ic] = s
            if slope: A[row, ib] = s*w
            A[row, iz+w] = -s
            A[row, ie] = -1
            lo.append(-np.inf); hi.append(s*t)
    c = np.zeros(k); c[ie] = 1
    integrality = np.zeros(k); integrality[iz:iz+n+1] = 1
    lb = np.zeros(k); ub = np.ones(k)
    lb[iz:iz+n+1] = -(len(primes)+2+ (n if slope else 0)); ub[iz:iz+n+1] = len(primes)+2+(n if slope else 0)
    ub[ie] = 0.5
    if not slope: ub[ib] = 0
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integrality, bounds=Bounds(lb,ub), options={'time_limit':tl,'mip_rel_gap':1e-6})
    return res
if __name__ == '__main__':
    n = int(sys.argv[1]); primes = [int(t) for t in sys.argv[2].split(',')]
    slope = (sys.argv[3] == '1') if len(sys.argv) > 3 else True
    r = solve(n, primes, slope=slope, tl=float(sys.argv[4]) if len(sys.argv)>4 else 120)
    print(n, primes, 'slope' if slope else 'noslope', 'status', r.status, 'e*=', r.fun, 'gap', getattr(r,'mip_gap',None))
