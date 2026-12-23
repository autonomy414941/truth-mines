# Block-symmetric search: a(w_1..w_r) = sum_{1<=|i|<=d} c_i prod C(w_j,i_j) mod 2 on blocks of sizes k_j, a(0)=0;
# a' = a XOR [w=0]; F_3-degree of a' via multi-binomial (Newton) coefficients.  Reports min F_3 degree over all a.
import sys, itertools, numpy as np
from math import comb
def search(ks, d):
    r = len(ks); k = sum(ks)
    grid = list(itertools.product(*[range(t + 1) for t in ks]))
    gi = {g: n for n, g in enumerate(grid)}
    mons = [i for i in grid if 1 <= sum(i) <= d]
    B = np.array([[int(np.prod([comb(w[j], i[j]) for j in range(r)])) & 1 for w in grid] for i in mons], dtype=np.uint8)
    # Newton transform over F_3: e_i = sum_{w<=i} prod (-1)^(i_j-w_j) C(i_j,w_j) a'(w)
    T = np.zeros((len(grid), len(grid)), dtype=np.int64)
    for n, i in enumerate(grid):
        for w in itertools.product(*[range(t + 1) for t in i]):
            T[n, gi[w]] = int(np.prod([(-1) ** (i[j] - w[j]) * comb(i[j], w[j]) for j in range(r)])) % 3
    lev = np.array([sum(i) for i in grid])
    m = len(mons); best = k; bestc = None; chunk = 1 << 16
    for start in range(0, 1 << m, chunk):
        idx = np.arange(start, min(start + chunk, 1 << m), dtype=np.int64)
        C = ((idx[:, None] >> np.arange(m)) & 1).astype(np.uint8)
        A = (C @ B) & 1
        A[:, gi[tuple([0] * r)]] ^= 1
        E = (A.astype(np.int64) @ T.T) % 3
        nz = E != 0
        deg = np.where(nz, lev[None, :], 0).max(axis=1)
        j = int(deg.argmin())
        if deg[j] < best: best = int(deg[j]); bestc = [mons[t] for t in range(m) if C[j, t]]
    return k, best, bestc
if __name__ == '__main__':
    d = int(sys.argv[1])
    for spec in sys.argv[2:]:
        ks = tuple(int(t) for t in spec.split('+'))
        k, best, bestc = search(ks, d)
        flag = "  <-- d+D < k" if d + best < k else ""
        print(f"d={d} blocks={spec} k={k}: min D = {best}, d+D-k = {d+best-k}{flag}", flush=True)
