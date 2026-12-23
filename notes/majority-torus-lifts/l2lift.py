# For f = THR_r on the k-cube: does some integer lift z = f (mod 2) have |2^k zhat(S)| = 1 for ALL |S| > d ?
# High parts of lifts form the coset v0 + 2 L', L' = Z-span{ 2^|T| * [T subset S] : T subset [k] } (restricted to |S|>d).
import itertools, sys
import numpy as np
from math import comb

def howell(G, K):
    """Echelon form over Z/2^K of the row space of G. Returns list of (col, val, row)."""
    mod = 1 << K
    rows = [r % mod for r in G]
    rows = [r for r in rows if r.any()]
    piv = []
    ncol = G.shape[1]
    for j in range(ncol):
        best = None; bv = K
        for idx, r in enumerate(rows):
            e = int(r[j])
            if e:
                v = (e & -e).bit_length() - 1
                if v < bv:
                    bv = v; best = idx
                    if v == 0: break
        if best is None: continue
        p = rows.pop(best)
        e = int(p[j]); u = e >> bv
        uinv = pow(u, -1, mod)
        p = (p * uinv) % mod           # entry becomes 2^bv (mod 2^K) up to multiples of 2^K
        newrows = []
        for r in rows:
            e = int(r[j])
            if e:
                r = (r - (e >> bv) * p) % mod
            if r.any(): newrows.append(r)
        if bv > 0:
            extra = (p * (1 << (K - bv))) % mod
            if extra.any(): newrows.append(extra)
        rows = newrows
        piv.append((j, bv, p))
    return piv

def member(piv, b, K):
    mod = 1 << K
    b = b % mod
    for (j, v, p) in piv:
        e = int(b[j])
        if e == 0: continue
        if e % (1 << v): return False
        b = (b - (e >> v) * p) % mod
    return not b.any()

def test(k, d, r):
    pts = list(itertools.product([0,1], repeat=k))
    high = [S for m in range(d+1, k+1) for S in itertools.combinations(range(k), m)]
    hidx = {S:i for i,S in enumerate(high)}
    # v0(S) = sum_{|x|>=r} (-1)^{|x cap S|}
    v0 = np.zeros(len(high), dtype=np.int64)
    for x in pts:
        if sum(x) >= r:
            for i,S in enumerate(high):
                v0[i] += -1 if sum(x[j] for j in S) & 1 else 1
    K = k + 1
    G = []
    for m in range(0, k+1):
        for T in itertools.combinations(range(k), m):
            Ts = set(T)
            row = np.zeros(len(high), dtype=np.int64)
            for i,S in enumerate(high):
                if Ts.issubset(S): row[i] = 1 << m
            G.append(row)
    G = np.array(G, dtype=np.int64)
    piv = howell(G, K)
    if v0[0] % 2 == 0: return None
    sp = np.where(v0 % 4 == 1, 1, -1)
    res = []
    for sgn in (1, -1):
        sig = sgn * sp
        b = (sig - v0) // 2
        res.append(member(piv, b, K))
    return res

if __name__ == "__main__":
    k = int(sys.argv[1])
    for d in range(1, k):
        out = []
        for r in range(1, k+1):
            if comb(k-1, r-1) % 2 == 0:
                out.append(f"r={r}:even"); continue
            t = test(k, d, r)
            out.append(f"r={r}:{'YES' if any(t) else 'NO'}")
        print(f"k={k} d={d}  " + "  ".join(out), flush=True)
