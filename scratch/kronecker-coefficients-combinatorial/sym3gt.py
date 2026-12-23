# Fast implementation of the three-factor model using Gelfand-Tsetlin bases (arithmetic mod a prime).
#   G_kappa(lam,mu,nu) = { psi in (S_lam[kappa] (x) S_mu[kappa] (x) S_nu[kappa])^Stab(kappa) :
#        (E_k^s (x) E_k^t (x) E_k^c) psi = 0 for every simple root k and s+t+c = kappa_{k+1}+1 }
import sys, itertools, math
import numpy as np
from collections import defaultdict
from kron import partitions, kron
from sym3k import ssyt
Pm = 65521

def inv(x): return pow(int(x) % Pm, Pm - 2, Pm)

def pattern(T, N):
    """GT pattern of an SSYT with entries in 1..N: tuple of rows k=1..N (row k has k entries)"""
    rows = []
    for k in range(1, N + 1):
        shp = [sum(1 for x in r if x <= k) for r in T]
        shp = shp[:k] + [0] * (k - len(shp))
        rows.append(tuple(shp))
    return tuple(rows)

class Rep:
    def __init__(self, lam, N):
        self.lam = tuple(lam) + (0,) * (N - len(lam)); self.N = N
        self.spaces = {}; self.Emat = {}; self.Fmat = {}
    def space(self, wt):
        if wt not in self.spaces:
            if min(wt) < 0: pats = []
            else: pats = [pattern(T, self.N) for T in ssyt(self.lam, wt)]
            self.spaces[wt] = (pats, {p: i for i, p in enumerate(pats)})
        return self.spaces[wt]
    def dim(self, wt): return len(self.space(wt)[0])
    def E(self, k, wt):
        """matrix (float array of residues) of E_{k,k+1}: S[wt] -> S[wt + e_k - e_{k+1}], k = 1..N-1"""
        key = (k, wt)
        if key in self.Emat: return self.Emat[key]
        src, _ = self.space(wt)
        w2 = list(wt); w2[k - 1] += 1; w2[k] -= 1; w2 = tuple(w2)
        tgt, tix = self.space(w2)
        A = np.zeros((len(tgt), len(src)))
        for c, Lm in enumerate(src):
            rk = Lm[k - 1]; rk1 = Lm[k]
            for i in range(k):
                new = list(rk); new[i] += 1
                P2 = Lm[:k - 1] + (tuple(new),) + Lm[k:]
                r = tix.get(P2)
                if r is None: continue
                li = rk[i] - i
                num = 1
                for j in range(k + 1): num *= (li - (rk1[j] - j))
                den = 1
                for j in range(k):
                    if j != i: den *= (li - (rk[j] - j))
                A[r, c] = (-num % Pm) * inv(den) % Pm
        self.Emat[key] = A
        return A
    def F(self, k, wt):
        """matrix of E_{k+1,k}: S[wt] -> S[wt - e_k + e_{k+1}]"""
        key = (k, wt)
        if key in self.Fmat: return self.Fmat[key]
        src, _ = self.space(wt)
        w2 = list(wt); w2[k - 1] -= 1; w2[k] += 1; w2 = tuple(w2)
        tgt, tix = self.space(w2)
        A = np.zeros((len(tgt), len(src)))
        for c, Lm in enumerate(src):
            rk = Lm[k - 1]; rkm = Lm[k - 2] if k >= 2 else ()
            for i in range(k):
                new = list(rk); new[i] -= 1
                P2 = Lm[:k - 1] + (tuple(new),) + Lm[k:]
                r = tix.get(P2)
                if r is None: continue
                li = rk[i] - i
                num = 1
                for j in range(k - 1): num *= (li - (rkm[j] - j))
                den = 1
                for j in range(k):
                    if j != i: den *= (li - (rk[j] - j))
                A[r, c] = (num % Pm) * inv(den) % Pm
        self.Fmat[key] = A
        return A
    def Eij(self, i, j, wt):
        """matrix of E_{i,j} (1 <= i < j <= N): S[wt] -> S[wt + e_i - e_j], via E_ij = [E_{i,j-1}, E_{j-1,j}]"""
        if j == i + 1: return self.E(i, wt)
        key = ('ij', i, j, wt)
        if key in self.Emat: return self.Emat[key]
        w1 = list(wt); w1[j - 2] += 1; w1[j - 1] -= 1; w1 = tuple(w1)      # after E_{j-1,j}
        w2 = list(wt); w2[i - 1] += 1; w2[j - 2] -= 1; w2 = tuple(w2)      # after E_{i,j-1}
        wt2 = list(wt); wt2[i - 1] += 1; wt2[j - 1] -= 1; wt2 = tuple(wt2)
        A = np.zeros((self.dim(wt2), self.dim(wt)))
        if min(w1) >= 0 and self.dim(w1): A = A + self.Eij(i, j - 1, w1) @ self.E(j - 1, wt)
        if min(w2) >= 0 and self.dim(w2): A = A - self.E(j - 1, w2) @ self.Eij(i, j - 1, wt)
        A = np.mod(A, Pm)
        self.Emat[key] = A
        return A
    def Eijpow(self, i, j, wt, smax):
        out = [np.eye(self.dim(wt))]
        w = wt
        for s in range(1, smax + 1):
            A = self.Eij(i, j, w)
            M = np.mod(A @ out[-1], Pm)
            if M.shape[0] == 0 or not M.any(): break
            out.append(M)
            w = list(w); w[i - 1] += 1; w[j - 1] -= 1; w = tuple(w)
        return out
    def Epow(self, k, wt, smax):
        """list of matrices of E_k^s : S[wt] -> S[wt + s alpha_k], s = 0..(until zero or smax)"""
        out = [np.eye(self.dim(wt))]
        w = wt
        for s in range(1, smax + 1):
            A = self.E(k, w)
            M = np.mod(A @ out[-1], Pm)
            if M.shape[0] == 0 or not M.any(): break
            out.append(M)
            w = list(w); w[k - 1] += 1; w[k] -= 1; w = tuple(w)
        return out
    def swap(self, k, wt):
        """permutation matrix swapping basis vectors k, k+1 of C^N, on S[wt] (requires wt_k = wt_{k+1})"""
        d = self.dim(wt)
        m = wt[k - 1]
        W = np.zeros((d, d))
        # w = exp(E) exp(-F) exp(E) restricted to the weight space: sum over c, b, a with c - b + a = 0
        Ec = self.Epow(k, wt, m)                       # E^c : wt -> wt + c alpha
        for c in range(len(Ec)):
            wc = list(wt); wc[k - 1] += c; wc[k] -= c; wc = tuple(wc)
            cur = Ec[c]; w = wc
            coef_c = inv(math.factorial(c))
            b = 0
            while True:
                a = b - c
                if a >= 0:
                    # now at weight wc - b alpha = wt - a alpha ; apply E^a to return to wt
                    back = cur; w2 = w; ok = True
                    for _ in range(a):
                        back = np.mod(self.E(k, w2) @ back, Pm)
                        w2 = list(w2); w2[k - 1] += 1; w2[k] -= 1; w2 = tuple(w2)
                    cf = coef_c * inv(math.factorial(b)) * inv(math.factorial(a)) % Pm
                    if b % 2: cf = (-cf) % Pm
                    W = np.mod(W + cf * back, Pm)
                # apply F once more
                nxt = list(w); nxt[k - 1] -= 1; nxt[k] += 1; nxt = tuple(nxt)
                if min(nxt) < 0 or self.dim(nxt) == 0: break
                cur = np.mod(self.F(k, w) @ cur, Pm); w = nxt; b += 1
                if not cur.any(): break
        if m % 2: W = np.mod(-W, Pm)
        return W

def kernel(Y):
    Y = np.mod(Y, Pm).copy()
    R, C = Y.shape
    piv = []; r = 0
    for c in range(C):
        if r == R: break
        nz = np.nonzero(Y[r:, c])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]
        if pr != r: Y[[r, pr]] = Y[[pr, r]]
        Y[r] = np.mod(Y[r] * inv(Y[r, c]), Pm)
        oth = np.nonzero(Y[:, c])[0]; oth = oth[oth != r]
        if len(oth): Y[oth] = np.mod(Y[oth] - np.outer(Y[oth, c], Y[r]), Pm)
        piv.append(c); r += 1
    pset = set(piv)
    free = [c for c in range(C) if c not in pset]
    K = np.zeros((C, len(free)))
    for fi, f in enumerate(free): K[f, fi] = 1
    if piv and free: K[np.array(piv)[:, None], np.arange(len(free))[None, :]] = np.mod(-Y[:len(piv)][:, free], Pm)
    return K

rng = np.random.default_rng(12345)
def compress(Y, k):
    """replace Y (rows x k) by a random combination with k+16 rows (same kernel with high probability)"""
    if Y.shape[0] <= k + 16: return Y
    out = np.zeros((k + 16, Y.shape[1]))
    step = max(1, (1 << 20) // max(1, Y.shape[1]))
    for st in range(0, Y.shape[0], 4096):
        blk = Y[st:st + 4096]
        Rm = rng.integers(0, Pm, size=(k + 16, blk.shape[0])).astype(float)
        out = np.mod(out + np.mod(Rm @ blk, Pm), Pm)
    return out

def apply3(A1, A2, A3, B, dims):
    d1, d2, d3 = dims; k = B.shape[1]
    T = B.reshape(d1, d2, d3, k)
    T = np.mod(np.tensordot(A1, T, axes=([1], [0])), Pm)             # (e1,d2,d3,k)
    T = np.mod(np.tensordot(A2, T, axes=([1], [1])), Pm)             # (e2,e1,d3,k)
    T = np.mod(np.tensordot(A3, T, axes=([1], [2])), Pm)             # (e3,e2,e1,k)
    return np.ascontiguousarray(T.transpose(2, 1, 0, 3)).reshape(-1, k)

_reps = {}
def getrep(lam, N):
    key = (tuple(lam), N)
    if key not in _reps: _reps[key] = Rep(lam, N)
    return _reps[key]

ALLPAIRS = True
def G_dim(lam, mu, nu, kappa, use_stab=True, margin=1, allpairs=None):
    if allpairs is None: allpairs = ALLPAIRS
    N = len(kappa)
    R = [getrep(x, N) for x in (lam, mu, nu)]
    dims = tuple(r.dim(kappa) for r in R)
    d = dims[0] * dims[1] * dims[2]
    if d == 0: return 0
    B = np.eye(d)
    prs = [(i, i + 1) for i in range(1, N)]
    if allpairs: prs += [(i, j) for gap in range(2, N) for i in range(1, N - gap + 1) for j in [i + gap]]
    for (pi, pj) in prs:
        k = pj - 1
        if kappa[k] == 0: continue
        Ms = [r.Eijpow(pi, pj, kappa, kappa[k]) for r in R]
        tot = kappa[k] + margin
        for s in range(len(Ms[0])):
            for t in range(len(Ms[1])):
                c = tot - s - t
                if c < 0 or c >= len(Ms[2]): continue
                Y = apply3(Ms[0][s], Ms[1][t], Ms[2][c], B, dims)
                Y = compress(Y, B.shape[1])
                K = kernel(Y)
                B = np.mod(B @ K, Pm)
                if B.shape[1] == 0: return 0
    if use_stab:
        for k in range(1, N):
            if kappa[k - 1] == kappa[k]:
                S = [r.swap(k, kappa) for r in R]
                Y = np.mod(apply3(S[0], S[1], S[2], B, dims) - B, Pm)
                Y = compress(Y, B.shape[1])
                K = kernel(Y)
                B = np.mod(B @ K, Pm)
                if B.shape[1] == 0: return 0
    return B.shape[1]

def content_sum(lam): return sum(j - i for i, r in enumerate(lam) for j in range(r))

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "selftest":
        for lam in [(3, 2, 1), (4, 2), (2, 2, 1, 1), (3, 3, 2)]:
            N = 4
            r = Rep(lam, N); ok = True
            for wt in itertools.product(range(sum(lam) + 1), repeat=N):
                if sum(wt) != sum(lam) or r.dim(wt) == 0: continue
                for k in range(1, N):
                    up = list(wt); up[k - 1] += 1; up[k] -= 1; up = tuple(up)
                    dn = list(wt); dn[k - 1] -= 1; dn[k] += 1; dn = tuple(dn)
                    EF = np.mod(r.E(k, dn) @ r.F(k, wt), Pm) if min(dn) >= 0 else np.zeros((r.dim(wt),) * 2)
                    FE = np.mod(r.F(k, up) @ r.E(k, wt), Pm) if min(up) >= 0 else np.zeros((r.dim(wt),) * 2)
                    H = (wt[k - 1] - wt[k]) % Pm
                    if not np.array_equal(np.mod(EF - FE, Pm), np.mod(H * np.eye(r.dim(wt)), Pm)): ok = False
                    if wt[k - 1] == wt[k]:
                        S = r.swap(k, wt)
                        if not np.array_equal(np.mod(S @ S, Pm), np.eye(r.dim(wt))): ok = False; print("swap^2 != 1", lam, wt, k)
            print("selftest", lam, "OK" if ok else "FAILED")
    elif mode == "all":
        nmin, nmax = int(sys.argv[2]), int(sys.argv[3])
        for n in range(nmin, nmax + 1):
            parts = list(partitions(n))
            total = defaultdict(int)
            for kap in parts:
                N = len(kap)
                PN = [l for l in parts if len(l) <= N]
                for a, lam in enumerate(PN):
                    for b, mu in enumerate(PN[:a + 1]):
                        for nu in PN[:b + 1]:
                            if kap == (1,) * n and n >= 6:
                                # proved closed form for kappa = (1^n): all of g if the content sum is -C(n,2), else 0
                                val = kron(lam, mu, nu) if content_sum(lam) + content_sum(mu) + content_sum(nu) == -n * (n - 1) // 2 else 0
                            else:
                                val = G_dim(lam, mu, nu, kap)
                            total[(lam, mu, nu)] += val
                print("   n=%d kappa=%s done" % (n, kap), flush=True)
            bad = tot = 0
            for a, lam in enumerate(parts):
                for b, mu in enumerate(parts[:a + 1]):
                    for nu in parts[:b + 1]:
                        tot += 1
                        if total[(lam, mu, nu)] != kron(lam, mu, nu):
                            bad += 1
                            if bad <= 8: print("  MISMATCH", lam, mu, nu, "model", total[(lam, mu, nu)], "g", kron(lam, mu, nu))
            print("n=%d: triples %d, mismatches %d" % (n, tot, bad), flush=True)
    elif mode == "one":
        lam, mu, nu = eval(sys.argv[2]), eval(sys.argv[3]), eval(sys.argv[4])
        n = sum(lam); maxparts = int(sys.argv[5]) if len(sys.argv) > 5 else n
        tot = 0
        for kap in partitions(n):
            if len(kap) > maxparts: continue
            R = [getrep(x, len(kap)) for x in (lam, mu, nu)]
            if len(kap) < max(len(lam), len(mu), len(nu)): continue
            dd = tuple(r.dim(kap) for r in R)
            if 0 in dd: continue
            v = G_dim(lam, mu, nu, kap)
            tot += v
            print("  kappa", kap, "weight-space dims", dd, "dim G =", v, flush=True)
        print("sum over kappa with at most %d parts: %d" % (maxparts, tot))
