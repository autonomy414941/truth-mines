# Test of a "functional realization" for two-row Kronecker coefficients (N = 3 points):
#   G_kappa(lam, mu) = { psi in S_lam[kappa] (x) S_mu[kappa] (x) Sym^kappa(W)  (W = C^2, one copy per point) :
#        (E_ij^s (x) E_ij^t) psi is divisible by [w_i, w_j]^(s+t)  for all i<j, s+t >= 1,
#        psi invariant under the stabiliser of kappa in S_3 }
# Conjecture tested:  sum over partitions kappa of  ch G_kappa  =  (s_lam * s_mu)(1, q).
import sys, itertools
from fractions import Fraction
from collections import defaultdict
from kron import partitions, kron
from rule33 import exact_char
N = 3
P = 2147483647

def padd(a, b, c=1):
    for k, v in b.items():
        nv = a.get(k, 0) + c * v
        if nv: a[k] = nv
        elif k in a: del a[k]
    return a
def pmul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            nv = out.get(k, 0) + v1 * v2
            if nv: out[k] = nv
            elif k in out: del out[k]
    return out
def ppow(a, n):
    out = {(0,) * 9: 1}
    for _ in range(n): out = pmul(out, a)
    return out
def var(r, k):
    e = [0] * 9; e[3 * r + k] = 1
    return {tuple(e): 1}
def E(i, j, f):
    """sum_r y_{r,i} d/dy_{r,j}"""
    out = {}
    for k, v in f.items():
        for r in range(3):
            ej = k[3 * r + j]
            if ej:
                kk = list(k); kk[3 * r + j] -= 1; kk[3 * r + i] += 1
                kk = tuple(kk)
                nv = out.get(kk, 0) + v * ej
                if nv: out[kk] = nv
                elif kk in out: del out[kk]
    return out
def swapcols(i, j, f):
    out = {}
    for k, v in f.items():
        kk = list(k)
        for r in range(3):
            kk[3 * r + i], kk[3 * r + j] = kk[3 * r + j], kk[3 * r + i]
        out[tuple(kk)] = v
    return out
def weight(f):
    k = next(iter(f))
    return tuple(sum(k[3 * r + c] for r in range(3)) for c in range(3))

D1 = var(0, 0)
D12 = padd(pmul(var(0, 0), var(1, 1)), pmul(var(0, 1), var(1, 0)), -1)
def det3():
    out = {}
    for perm in itertools.permutations(range(3)):
        sgn = 1
        for x in range(3):
            for y in range(x + 1, 3):
                if perm[x] > perm[y]: sgn = -sgn
        t = {(0,) * 9: sgn}
        for r in range(3): t = pmul(t, var(r, perm[r]))
        padd(out, t)
    return out
D123 = det3()

def reduce_basis(vecs):
    """Gaussian elimination on dict vectors (Fractions); returns independent subset (reduced)."""
    basis = []   # list of (pivot, vec)
    for v in vecs:
        v = {k: Fraction(x) for k, x in v.items()}
        for piv, b in basis:
            if piv in v:
                c = v[piv] / b[piv]
                for k, x in b.items():
                    nv = v.get(k, 0) - c * x
                    if nv: v[k] = nv
                    else: v.pop(k, None)
        if v:
            piv = min(v)
            basis.append((piv, v))
    return basis

def coords(v, basis):
    """coordinates of v in the span of basis (list of (pivot, vec)); returns list or None"""
    v = {k: Fraction(x) for k, x in v.items()}
    cs = []
    for piv, b in basis:
        if piv in v:
            c = v[piv] / b[piv]
            for k, x in b.items():
                nv = v.get(k, 0) - c * x
                if nv: v[k] = nv
                else: v.pop(k, None)
            cs.append(c)
        else: cs.append(Fraction(0))
    if v: return None
    return cs

_rep_cache = {}
def rep(lam):
    """weight spaces of S_lam(C^3): dict weight -> list of polynomial vectors (a basis, as (pivot, vec) list)"""
    lam = tuple(lam) + (0,) * (3 - len(lam))
    if lam in _rep_cache: return _rep_cache[lam]
    h = pmul(pmul(ppow(D1, lam[0] - lam[1]), ppow(D12, lam[1] - lam[2])), ppow(D123, lam[2]))
    spaces = {lam: reduce_basis([h])}
    cand = defaultdict(list)
    todo = [lam]
    seen = {lam}
    # process weights in order of decreasing (wt . (2,1,0))-height
    order = [lam]
    while order:
        order.sort(key=lambda w: (2 * w[0] + w[1]), reverse=True)
        w = order.pop(0)
        if w != lam:
            spaces[w] = reduce_basis(cand[w])
        for (i, j) in ((1, 0), (2, 1)):
            for piv, b in spaces[w]:
                g = E(i, j, b)
                if g:
                    w2 = list(w); w2[j] -= 1; w2[i] += 1; w2 = tuple(w2)
                    cand[w2].append(g)
                    if w2 not in seen:
                        seen.add(w2); order.append(w2)
    spaces = {w: b for w, b in spaces.items() if b}
    _rep_cache[lam] = spaces
    return spaces

def power_images(lam, kappa, i, j, smax):
    """for s = 0..smax: coordinate matrices C_s (rows: basis of S_lam[kappa]; cols: a basis of the image of E_ij^s)"""
    sp = rep(lam)
    base = [b for piv, b in sp[kappa]]
    out = []
    cur = base
    for s in range(smax + 1):
        if s > 0: cur = [E(i, j, v) if v else {} for v in cur]
        nz = [v for v in cur if v]
        bas = reduce_basis(nz)
        mat = []
        for v in cur:
            mat.append(coords(v, bas) if v else [Fraction(0)] * len(bas))
        out.append(mat)
        if not bas: break
    return out

def nullity_mod(rows, ncols):
    """dimension of the null space of a list of sparse rows (dict col->Fraction) mod P"""
    import numpy as np
    if ncols == 0: return 0
    if not rows: return ncols
    A = np.zeros((len(rows), ncols), dtype=np.int64)
    for r, row in enumerate(rows):
        for c, v in row.items():
            v = Fraction(v)
            A[r, c] = (v.numerator % P) * pow(v.denominator % P, P - 2, P) % P
    rank = 0
    Rn, Cn = A.shape
    for c in range(Cn):
        nzr = np.nonzero(A[rank:, c])[0]
        if len(nzr) == 0: continue
        pr = rank + nzr[0]
        if pr != rank: A[[rank, pr]] = A[[pr, rank]]
        inv = pow(int(A[rank, c]), P - 2, P)
        A[rank] = (A[rank] * inv) % P
        for o in np.nonzero(A[:, c])[0]:
            if o != rank: A[o] = (A[o] - A[o, c] * A[rank]) % P
        rank += 1
        if rank == Rn: break
    return ncols - rank

def G_char(lam, mu, kappa, use_stab=True, verbose=False):
    n = sum(kappa)
    spl, spm = rep(lam), rep(mu)
    if kappa not in spl or kappa not in spm: return [0] * (n + 1)
    dl, dm = len(spl[kappa]), len(spm[kappa])
    out = [0] * (n + 1)
    pairs = [(0, 1), (1, 2), (0, 2)]
    imgs = {}
    for (i, j) in pairs:
        smax = n
        imgs[(i, j)] = (power_images(lam, kappa, i, j, smax), power_images(mu, kappa, i, j, smax))
    # stabiliser generators
    stabs = []
    if use_stab:
        for i in range(2):
            if kappa[i] == kappa[i + 1]:
                Sl = [coords(swapcols(i, i + 1, b), spl[kappa]) for piv, b in spl[kappa]]
                Sm = [coords(swapcols(i, i + 1, b), spm[kappa]) for piv, b in spm[kappa]]
                stabs.append((i, Sl, Sm))
    from math import comb
    for k in range(n + 1):
        # unknowns: (a, b, t) with t = (t0,t1,t2), sum t = k, t_i <= kappa_i ; monomial prod z_i^{t_i}
        ts = [t for t in itertools.product(*[range(kappa[i] + 1) for i in range(3)]) if sum(t) == k]
        if not ts: continue
        idx = {}
        for a in range(dl):
            for b in range(dm):
                for t in ts: idx[(a, b, t)] = len(idx)
        rows = []
        for (i, j) in pairs:
            Il, Im = imgs[(i, j)]
            l = 3 - i - j
            for s in range(len(Il)):
                for s2 in range(len(Im)):
                    r = s + s2
                    if r == 0: continue
                    Cl, Cm = Il[s], Im[s2]
                    if not Cl or not Cm or not Cl[0] or not Cm[0]: continue
                    for u in range(len(Cl[0])):
                        for u2 in range(len(Cm[0])):
                            # g(z) = sum_{a,b} Cl[a][u] Cm[b][u2] c_{ab}(z); need d^tau/dz_i^tau g |_{z_i=z_j} = 0, tau<r
                            for tau in range(r):
                                eqs = defaultdict(dict)   # key (t_l, m) -> row
                                for a in range(dl):
                                    if not Cl[a][u]: continue
                                    for b in range(dm):
                                        cf = Cl[a][u] * Cm[b][u2]
                                        if not cf: continue
                                        for t in ts:
                                            if t[i] < tau: continue
                                            fall = 1
                                            for x in range(tau): fall *= (t[i] - x)
                                            key = (t[l], t[i] - tau + t[j])
                                            row = eqs[key]
                                            col = idx[(a, b, t)]
                                            row[col] = row.get(col, 0) + cf * fall
                                rows.extend(r_ for r_ in eqs.values() if r_)
        for (i, Sl, Sm) in stabs:
            # psi = sigma psi : c'_{a'b'}(t swapped) = sum_{a,b} Sl[a][a'] Sm[b][b'] c_{ab}(t)
            for a2 in range(dl):
                for b2 in range(dm):
                    for t in ts:
                        tsw = list(t); tsw[i], tsw[i + 1] = tsw[i + 1], tsw[i]; tsw = tuple(tsw)
                        row = {idx[(a2, b2, tsw)]: Fraction(-1)}
                        for a in range(dl):
                            if not Sl[a][a2]: continue
                            for b in range(dm):
                                cf = Sl[a][a2] * Sm[b][b2]
                                if cf:
                                    col = idx[(a, b, t)]
                                    row[col] = row.get(col, 0) + cf
                        row = {c: v for c, v in row.items() if v}
                        if row: rows.append(row)
        out[k] = nullity_mod(rows, len(idx))
    return out

if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    for n in range(nmin, nmax + 1):
        P3 = [l for l in partitions(n) if len(l) <= 3]
        bad = tot = 0
        for lam in P3:
            for mu in P3:
                if mu > lam: continue
                L = lam + (0,) * (3 - len(lam)); Mu = mu + (0,) * (3 - len(mu))
                pred = [0] * (n + 1)
                detail = []
                for kap in P3:
                    K = kap + (0,) * (3 - len(kap))
                    ch = G_char(L, Mu, K)
                    if any(ch): detail.append((K, ch))
                    for x in range(n + 1): pred[x] += ch[x]
                ex = exact_char(lam, mu, n)
                tot += 1
                if pred != ex:
                    bad += 1
                    if bad <= 5: print("  MISMATCH", lam, mu, "pred", pred, "exact", ex, detail)
        print("n=%d: pairs %d, mismatches %d" % (n, tot, bad), flush=True)
