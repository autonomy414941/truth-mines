# Three-fold symmetric model:  for a partition kappa of n (N points),
#   Gsym_kappa(lam,mu,nu) = { psi in (S_lam[kappa] (x) S_mu[kappa] (x) S_nu[kappa])^Stab(kappa) :
#        E_ij^s (x) E_ij^t (x) E_ij^c psi = 0  for all i<j and s+t+c = kappa_j + 1 }
# Test:  sum_kappa dim Gsym_kappa(lam,mu,nu)  vs  g(lam,mu,nu).
import sys, itertools
import numpy as np
from fractions import Fraction
from kron import partitions, kron
import funcN
Pm = 1000003

def tomod(M, ncols=None):
    if not M: return np.zeros((0, ncols or 0), dtype=np.int64)
    A = np.zeros((len(M), len(M[0])), dtype=np.int64)
    for r, row in enumerate(M):
        for c, v in enumerate(row):
            if v:
                v = Fraction(v)
                assert v.denominator % Pm != 0
                A[r, c] = (v.numerator % Pm) * pow(v.denominator % Pm, Pm - 2, Pm) % Pm
    return A

def kernel(Y):
    """columns K with Y K = 0 mod Pm"""
    Y = Y.copy() % Pm
    R, C = Y.shape
    piv = []
    r = 0
    for c in range(C):
        if r == R: break
        nz = np.nonzero(Y[r:, c])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]
        if pr != r: Y[[r, pr]] = Y[[pr, r]]
        Y[r] = (Y[r] * pow(int(Y[r, c]), Pm - 2, Pm)) % Pm
        oth = np.nonzero(Y[:, c])[0]
        oth = oth[oth != r]
        if len(oth):
            Y[oth] = (Y[oth] - np.outer(Y[oth, c], Y[r])) % Pm
        piv.append(c); r += 1
    free = [c for c in range(C) if c not in set(piv)]
    K = np.zeros((C, len(free)), dtype=np.int64)
    for f_i, f in enumerate(free):
        K[f, f_i] = 1
        for p_i, pc in enumerate(piv):
            K[pc, f_i] = (-Y[p_i, f]) % Pm
    return K

def apply3(A1, A2, A3, B, dims):
    """B: (d1*d2*d3, k); returns (A1^T (x) A2^T (x) A3^T) B  with Ai of shape (di, ei)"""
    d1, d2, d3 = dims
    k = B.shape[1]
    T = B.reshape(d1, d2, d3, k)
    T = np.tensordot(A1.T, T, axes=([1], [0])) % Pm            # (e1, d2, d3, k)
    T = np.tensordot(A2.T, T, axes=([1], [1])) % Pm            # (e2, e1, d3, k)
    T = np.tensordot(A3.T, T, axes=([1], [2])) % Pm            # (e3, e2, e1, k)
    return np.ascontiguousarray(T.transpose(2, 1, 0, 3)).reshape(-1, k)

_mats = {}
def mats(lam, kappa, i, j):
    key = (lam, kappa, i, j)
    if key not in _mats:
        _mats[key] = [tomod(C) for C in funcN.power_images(lam, kappa, i, j)]
    return _mats[key]
_sw = {}
def swapmat(lam, kappa, i):
    key = (lam, kappa, i)
    if key not in _sw:
        sp = funcN.rep(lam)[kappa]
        _sw[key] = tomod([funcN.coords(funcN.swapcols(i, i + 1, b), sp) for piv, b in sp])
    return _sw[key]

def Gsym_dim(lam, mu, nu, kappa, margin=1, use_stab=True, pairs=None):
    N = funcN.N
    reps = [funcN.rep(x) for x in (lam, mu, nu)]
    if any(kappa not in r for r in reps): return 0
    dims = tuple(len(r[kappa]) for r in reps)
    d = dims[0] * dims[1] * dims[2]
    B = np.eye(d, dtype=np.int64)
    if pairs is None: pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    for (i, j) in pairs:
        if kappa[j] == 0: continue
        Ms = [mats(x, kappa, i, j) for x in (lam, mu, nu)]
        tot = kappa[j] + margin
        for s in range(len(Ms[0])):
            for t in range(len(Ms[1])):
                c = tot - s - t
                if c < 0 or c >= len(Ms[2]): continue
                Y = apply3(Ms[0][s], Ms[1][t], Ms[2][c], B, dims)
                K = kernel(Y)
                B = (B @ K) % Pm
                if B.shape[1] == 0: return 0
    if use_stab:
        for i in range(N - 1):
            if kappa[i] == kappa[i + 1]:
                S = [swapmat(x, kappa, i) for x in (lam, mu, nu)]
                Y = (apply3(S[0], S[1], S[2], B, dims) - B) % Pm
                K = kernel(Y)
                B = (B @ K) % Pm
                if B.shape[1] == 0: return 0
    return B.shape[1]

if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    Nfix = int(sys.argv[3]) if len(sys.argv) > 3 else None
    for n in range(nmin, nmax + 1):
        N = Nfix or n
        funcN.setN(N); _mats.clear(); _sw.clear()
        PN = [l for l in partitions(n) if len(l) <= N]
        bad = tot = 0
        for a, lam in enumerate(PN):
            for b, mu in enumerate(PN[:a + 1]):
                for nu in PN[:b + 1]:
                    L, Mu, Nu = [x + (0,) * (N - len(x)) for x in (lam, mu, nu)]
                    detail = {}
                    for kap in PN:
                        K = kap + (0,) * (N - len(kap))
                        dd = Gsym_dim(L, Mu, Nu, K)
                        if dd: detail[kap] = dd
                    g = kron(lam, mu, nu)
                    tot += 1
                    if sum(detail.values()) != g:
                        bad += 1
                        if bad <= 12: print("  MISMATCH", lam, mu, nu, "model", sum(detail.values()), "g", g, detail)
        print("n=%d N=%d: triples %d, mismatches %d" % (n, N, tot, bad), flush=True)
