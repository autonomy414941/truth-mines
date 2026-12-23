# Claim S(p,q): a non-constant symmetric Boolean function on n variables has deg_p + deg_q >= n + 1.
# For each n, enumerate all 0/1 sequences on [0,n] with deg_p <= floor(n/2) and all with deg_q <= floor(n/2)
# (one of the two degrees is <= n/2 whenever the sum is <= n) and report the minimum of deg_p + deg_q.
import sys, numpy as np
from math import comb
def low_seqs(n, p, d):
    """all 0/1 sequences of length n+1 with (E-1)^(d+1) s = 0 mod p (rows of an int8 array)"""
    rows = 1 << (d + 1)
    S = np.zeros((rows, n + 1), dtype=np.int8)
    idx = np.arange(rows, dtype=np.int64)
    for i in range(d + 1): S[:, i] = (idx >> i) & 1
    coef = [(-1) ** (d - i) * comb(d + 1, i) % p for i in range(d + 1)]   # s(w+d+1) = sum coef_i s(w+i) mod p
    for w in range(n - d):
        acc = np.zeros(S.shape[0], dtype=np.int64)
        for i in range(d + 1):
            if coef[i]: acc += coef[i] * S[:, w + i]
        acc %= p
        keep = acc <= 1
        if not keep.all():
            S = S[keep]; acc = acc[keep]
        S[:, w + d + 1] = acc
    return S
def degrees(S, p, q):
    """Newton degrees mod p and mod q of each row"""
    m = S.shape[1]
    cur = S.astype(np.int64) % (p * q)
    dp = np.zeros(S.shape[0], dtype=np.int64); dq = np.zeros(S.shape[0], dtype=np.int64)
    for j in range(m):
        c0 = cur[:, 0]
        dp[c0 % p != 0] = j; dq[c0 % q != 0] = j
        if cur.shape[1] > 1: cur = (cur[:, 1:] - cur[:, :-1]) % (p * q)
    return dp, dq
def minsum(n, p, q):
    best = None; ex = None
    for (pp, qq) in ((p, q), (q, p)):
        S = low_seqs(n, pp, n // 2)
        nonconst = (S.min(axis=1) != S.max(axis=1))
        S = S[nonconst]
        if S.shape[0] == 0: continue
        dp, dq = degrees(S, pp, qq)
        tot = dp + dq
        i = int(tot.argmin())
        if best is None or tot[i] < best:
            best = int(tot[i]); ex = (pp, int(dp[i]), qq, int(dq[i]), ''.join(map(str, S[i])))
    return best, ex
if __name__ == '__main__':
    p, q, n0, n1 = map(int, sys.argv[1:5])
    for n in range(n0, n1 + 1):
        best, ex = minsum(n, p, q)
        if best is None:
            print(f"(p,q)=({p},{q}) n={n}: no non-constant sequence with a degree <= n/2 (so the sum is >= n+1)", flush=True); continue
        flag = "" if best >= n + 1 else "   <-- VIOLATION"
        print(f"(p,q)=({p},{q}) n={n}: min(deg_p+deg_q) over sequences with one degree <= n/2: {best} (n+1 = {n+1}); example deg_{ex[0]}={ex[1]}, deg_{ex[2]}={ex[3]} {ex[4]}{flag}", flush=True)
