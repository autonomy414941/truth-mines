# Checks on ALL non-constant 0/1 sequences s(0..n) (symmetric Boolean functions on n variables), n <= nmax:
#  (L)  deg_q >= n + 2 - pi_p,  pi_p = smallest power of p exceeding deg_p            (period-degree lemma)
#  (L7) deg_p >= min(n/2, (1 - 1/p) pi_p)                                              (lemma quoted from the literature)
#  (S)  deg_p + deg_q >= n + 1                                                         (conjectured sum inequality)
# and the minimum of max(deg_p, deg_q).
import sys, numpy as np
def newton_degs(S, mods):
    m = S.shape[1]; M = 1
    for x in mods: M *= x
    cur = S.astype(np.int64) % M
    degs = [np.zeros(S.shape[0], dtype=np.int64) for _ in mods]
    for j in range(m):
        c0 = cur[:, 0]
        for t, x in enumerate(mods): degs[t][c0 % x != 0] = j
        if cur.shape[1] > 1: cur = (cur[:, 1:] - cur[:, :-1]) % M
    return degs
def pipow(deg, p):
    out = np.ones_like(deg)
    for _ in range(40):
        out = np.where(out <= deg, out * p, out)
    return out
primes = [2, 3, 5, 7]
nmax = int(sys.argv[1])
for n in range(2, nmax + 1):
    rows = 1 << (n + 1)
    idx = np.arange(1, rows - 1, dtype=np.int64)            # non-constant sequences
    S = ((idx[:, None] >> np.arange(n + 1)) & 1).astype(np.int8)
    degs = dict(zip(primes, newton_degs(S, primes)))
    msgs = []
    for p in primes:
        pi = pipow(degs[p], p)
        okL7 = bool(np.all(degs[p] * p >= np.minimum(n * p / 2, (p - 1) * pi) - 1e-9))
        for q in primes:
            if q == p: continue
            okL = bool(np.all(degs[q] >= n + 2 - pi))
            if not okL: msgs.append(f"(L) fails p={p} q={q}")
            if p < q:
                okS = bool(np.all(degs[p] + degs[q] >= n + 1))
                if not okS: msgs.append(f"(S) fails p={p} q={q}")
        if not okL7: msgs.append(f"(L7) fails p={p}")
    mm = {(p, q): int(np.maximum(degs[p], degs[q]).min()) for p in primes for q in primes if p < q}
    print(f"n={n}: {'all checks pass' if not msgs else msgs}; min max(deg_p,deg_q): " + ", ".join(f"({p},{q}):{v}" for (p, q), v in mm.items()), flush=True)
