# F_3-degree and real degree of b = THR_h(x) XOR q(x), q a binary quadratic (graph), via Moebius transforms (numpy).
import numpy as np, sys
def mobius_mod(tab, n, p):
    t = tab.copy()
    for i in range(n):
        t = t.reshape(-1, 2, 1 << i)
        t[:, 1, :] = (t[:, 1, :] - t[:, 0, :]) % p
        t = t.reshape(-1)
    return t
def degs(n, edges, lin=(), thr=None, const=0):
    N = 1 << n
    x = np.arange(N, dtype=np.int64)
    wt = np.zeros(N, dtype=np.int64)
    bits = [(x >> i) & 1 for i in range(n)]
    for bcol in bits: wt += bcol
    q = np.zeros(N, dtype=np.int64) + const
    for (i, j) in edges: q += bits[i] * bits[j]
    for i in lin: q += bits[i]
    h = (n+1)//2 if thr is None else thr
    b = ((wt >= h).astype(np.int64) + q) % 2
    out = {}
    for p in (2, 3):
        m = mobius_mod(b % p, n, p)
        nz = np.nonzero(m)[0]
        out[p] = int(wt[nz].max()) if len(nz) else 0
    return out, b, wt
if __name__ == '__main__':
    for n in range(3, 20, 2):
        edges = [(i, (i+1) % n) for i in range(n)]
        o, b, wt = degs(n, edges)
        o2, _, _ = degs(n, [(i, i+1) for i in range(n-1)])
        o3, _, _ = degs(n, [])
        print(f'n={n}: deg3(MAJ xor cycle)={o[3]}  deg3(MAJ xor path)={o2[3]}  deg3(MAJ)={o3[3]} deg2(MAJ)={o3[2]}', flush=True)
