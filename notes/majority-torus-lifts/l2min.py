# Exact minimum of sum_{|S|>d} a_S^2 over integer lifts z = f (mod 2) on the k-cube, a_S = 2^k zhat(S).
# Lifts <-> integer Moebius coefficients c_T = ANF_T(f) (mod 2);  a_S = (-1)^|S| sum_{T >= S} 2^(k-|T|) c_T.
# Squares of integers are modelled exactly by tangent cuts (valid while |a_S| <= J+1).
import itertools, sys, time
import numpy as np
from math import comb
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def solve(k, d, r, Y=6, J=12, tl=600):
    high = [S for m in range(d+1, k+1) for S in itertools.combinations(range(k), m)]
    idx = {S:i for i,S in enumerate(high)}
    H = len(high)
    anf = lambda t: comb(t-1, r-1) % 2 if t >= r else 0
    # variables: y_T (H ints), t_S (H reals)
    nv = 2*H
    rows = []; lo = []; hi = []
    # a_S = sgn * ( sum_T>=S 2^(k-|T|) (anf + 2 y_T) ) ; build coefficient rows for a_S in terms of y and const
    acoef = []; aconst = []
    sets = [frozenset(S) for S in high]
    for i,S in enumerate(high):
        sgn = -1 if len(S) % 2 else 1
        co = {}
        const = 0
        for j,T in enumerate(high):
            if len(T) >= len(S) and sets[i] <= sets[j]:
                w = sgn * 2**(k-len(T))
                co[j] = 2*w
                const += w*anf(len(T))
        acoef.append(co); aconst.append(const)
    A = lil_matrix((2*(J+1)*H, nv)); ub = np.zeros(2*(J+1)*H); row = 0
    for i in range(H):
        for j in range(J+1):
            for s in (1,-1):
                # t_i >= s(2j+1) a_i - j(j+1)   <=>  s(2j+1)(sum co*y + const) - t_i <= j(j+1)
                for jj,w in acoef[i].items():
                    A[row, jj] = s*(2*j+1)*w
                A[row, H+i] = -1.0
                ub[row] = j*(j+1) - s*(2*j+1)*aconst[i]
                row += 1
    c = np.zeros(nv); c[H:] = 1.0
    integrality = np.zeros(nv); integrality[:H] = 1
    lb = np.concatenate([np.full(H, -Y), np.zeros(H)]); ubv = np.concatenate([np.full(H, Y), np.full(H, np.inf)])
    res = milp(c, constraints=LinearConstraint(A.tocsr(), -np.inf, ub), integrality=integrality,
               bounds=Bounds(lb, ubv), options={"time_limit": tl})
    y = np.round(res.x[:H]).astype(int) if res.x is not None else None
    a = None
    if y is not None:
        a = np.array([aconst[i] + sum(w*y[jj] for jj,w in acoef[i].items()) for i in range(H)])
    # no-lift value
    v0 = np.zeros(H, dtype=np.int64)
    for x in itertools.product([0,1], repeat=k):
        if sum(x) >= r:
            for i,S in enumerate(high):
                v0[i] += -1 if sum(x[j] for j in S) & 1 else 1
    return res, H, a, v0, y

if __name__ == "__main__":
    k = int(sys.argv[1]); ds = [int(t) for t in sys.argv[2].split(",")]
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    for d in ds:
        for r in range(1, k//2+1 + (k%2)):
            t0 = time.time()
            res, H, a, v0, y = solve(k, d, r, tl=tl)
            if a is None:
                print(f"k={k} d={d} r={r} no solution status={res.status}"); continue
            val = int((a*a).sum()); nol = int((v0*v0).sum())
            gap = getattr(res, 'mip_gap', None)
            print(f"k={k} d={d} r={r}  #high={H}  min_sum_a2={val}  no_lift={nol}  ratio_to_high={val/H:.3f}  "
                  f"L2dist={np.sqrt(val)/2**k:.5f}  maxabs_a={abs(a).max()} maxabs_y={abs(y).max()} gap={gap} t={time.time()-t0:.1f}s", flush=True)
