# General-N version of the functional model (see funcmodel.py).  Usage: python3 funcN.py N nmin nmax
import sys, itertools
from fractions import Fraction
from collections import defaultdict
from kron import partitions
from rule33 import exact_char
P = 2147483647
N = 3

def setN(n):
    global N, _rep_cache, _pi_cache
    N = n; _rep_cache = {}; _pi_cache = {}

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
    out = {(0,) * (N * N): 1}
    for _ in range(n): out = pmul(out, a)
    return out
def var(r, k):
    e = [0] * (N * N); e[N * r + k] = 1
    return {tuple(e): 1}
def E(i, j, f):
    out = {}
    for k, v in f.items():
        for r in range(N):
            ej = k[N * r + j]
            if ej:
                kk = list(k); kk[N * r + j] -= 1; kk[N * r + i] += 1
                kk = tuple(kk)
                nv = out.get(kk, 0) + v * ej
                if nv: out[kk] = nv
                elif kk in out: del out[kk]
    return out
def swapcols(i, j, f):
    out = {}
    for k, v in f.items():
        kk = list(k)
        for r in range(N):
            kk[N * r + i], kk[N * r + j] = kk[N * r + j], kk[N * r + i]
        out[tuple(kk)] = v
    return out
def minor(m):
    out = {}
    for perm in itertools.permutations(range(m)):
        sgn = 1
        for x in range(m):
            for y in range(x + 1, m):
                if perm[x] > perm[y]: sgn = -sgn
        t = {(0,) * (N * N): sgn}
        for r in range(m): t = pmul(t, var(r, perm[r]))
        padd(out, t)
    return out

def reduce_basis(vecs):
    basis = []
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
            basis.append((min(v), v))
    return basis
def coords(v, basis):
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
    lam = tuple(lam) + (0,) * (N - len(lam))
    if lam in _rep_cache: return _rep_cache[lam]
    h = {(0,) * (N * N): 1}
    for m in range(1, N + 1):
        ex = lam[m - 1] - (lam[m] if m < N else 0)
        if ex: h = pmul(h, ppow(minor(m), ex))
    spaces = {lam: reduce_basis([h])}
    cand = defaultdict(list)
    seen = {lam}
    order = [lam]
    hkey = lambda w: sum(w[i] * (N - i) for i in range(N))
    while order:
        order.sort(key=hkey, reverse=True)
        w = order.pop(0)
        if w != lam: spaces[w] = reduce_basis(cand[w])
        for i in range(N - 1):
            for piv, b in spaces[w]:
                g = E(i + 1, i, b)
                if g:
                    w2 = list(w); w2[i] -= 1; w2[i + 1] += 1; w2 = tuple(w2)
                    cand[w2].append(g)
                    if w2 not in seen:
                        seen.add(w2); order.append(w2)
    spaces = {w: b for w, b in spaces.items() if b}
    _rep_cache[lam] = spaces
    return spaces

_pi_cache = {}
def power_images(lam, kappa, i, j):
    key = (lam, kappa, i, j)
    if key in _pi_cache: return _pi_cache[key]
    sp = rep(lam)
    cur = [b for piv, b in sp[kappa]]
    out = []
    s = 0
    while True:
        if s > 0: cur = [E(i, j, v) if v else {} for v in cur]
        bas = reduce_basis([v for v in cur if v])
        if not bas: break
        out.append([coords(v, bas) if v else [Fraction(0)] * len(bas) for v in cur])
        s += 1
    _pi_cache[key] = out
    return out

def nullity_mod(rows, ncols):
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

def G_char(lam, mu, kappa, pairs=None, conds=None, use_stab=True):
    """q-character of G_kappa(lam,mu).  conds: optional predicate on (s,t) selecting which conditions to impose."""
    n = sum(kappa)
    spl, spm = rep(lam), rep(mu)
    if kappa not in spl or kappa not in spm: return [0] * (n + 1)
    dl, dm = len(spl[kappa]), len(spm[kappa])
    out = [0] * (n + 1)
    if pairs is None: pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    imgs = {(i, j): (power_images(lam, kappa, i, j), power_images(mu, kappa, i, j)) for (i, j) in pairs}
    stabs = []
    if use_stab:
        for i in range(N - 1):
            if kappa[i] == kappa[i + 1]:
                Sl = [coords(swapcols(i, i + 1, b), spl[kappa]) for piv, b in spl[kappa]]
                Sm = [coords(swapcols(i, i + 1, b), spm[kappa]) for piv, b in spm[kappa]]
                stabs.append((i, Sl, Sm))
    for k in range(n + 1):
        ts = [t for t in itertools.product(*[range(kappa[i] + 1) for i in range(N)]) if sum(t) == k]
        if not ts: continue
        idx = {}
        for a in range(dl):
            for b in range(dm):
                for t in ts: idx[(a, b, t)] = len(idx)
        rows = []
        for (i, j) in pairs:
            Il, Im = imgs[(i, j)]
            for s in range(len(Il)):
                for s2 in range(len(Im)):
                    r = s + s2
                    if r == 0: continue
                    if conds is not None and not conds(s, s2): continue
                    Cl, Cm = Il[s], Im[s2]
                    for u in range(len(Cl[0])):
                        for u2 in range(len(Cm[0])):
                            for tau in range(r):
                                eqs = defaultdict(dict)
                                for a in range(dl):
                                    if not Cl[a][u]: continue
                                    for b in range(dm):
                                        cf = Cl[a][u] * Cm[b][u2]
                                        if not cf: continue
                                        for t in ts:
                                            if t[i] < tau: continue
                                            fall = 1
                                            for x in range(tau): fall *= (t[i] - x)
                                            key = t[:i] + (t[i] - tau + t[j],) + t[i + 1:j] + (0,) + t[j + 1:]
                                            row = eqs[key]
                                            col = idx[(a, b, t)]
                                            row[col] = row.get(col, 0) + cf * fall
                                rows.extend(r_ for r_ in eqs.values() if r_)
        for (i, Sl, Sm) in stabs:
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
    setN(int(sys.argv[1]))
    nmin, nmax = int(sys.argv[2]), int(sys.argv[3])
    for n in range(nmin, nmax + 1):
        PN = [l for l in partitions(n) if len(l) <= N]
        bad = tot = 0
        for lam in PN:
            for mu in PN:
                if mu > lam: continue
                L = lam + (0,) * (N - len(lam)); Mu = mu + (0,) * (N - len(mu))
                pred = [0] * (n + 1)
                detail = []
                for kap in PN:
                    K = kap + (0,) * (N - len(kap))
                    ch = G_char(L, Mu, K)
                    if any(ch): detail.append((K, ch))
                    for x in range(n + 1): pred[x] += ch[x]
                ex = exact_char(lam, mu, n)
                tot += 1
                if pred != ex:
                    bad += 1
                    if bad <= 5: print("  MISMATCH", lam, mu, "pred", pred, "exact", ex, detail)
        print("N=%d n=%d: pairs %d, mismatches %d" % (N, n, tot, bad), flush=True)
