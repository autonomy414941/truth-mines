# Canonical refinement of S^lam (x) S^mu by contingency matrices, S_n (multilinear) form.
#
# H = S^lam (x) S^mu  sits in the span of biwords (u, v), u of content lam, v of content mu
# (position k carries the cell (u_k, v_k)).  A biword has a contingency matrix M (cell counts).
# For a generic strictly supermodular weight omega on cells, the leading-block filtration of H has
# graded pieces Q_M, S_n-submodules of the permutation module on biwords of type M.
# Output: for every M the decomposition of Q_M into Specht modules, i.e. the numbers d(M, nu).
import itertools, sys, pickle, random
import numpy as np
from collections import defaultdict
from kron import partitions, chi, kron, zee

P = 2147483647


def syts(lam):
    """standard Young tableaux of shape lam, as tuples: pos[k] = (row, col) of entry k+1"""
    n = sum(lam)
    res = []

    def rec(shape, cells):
        if len(cells) == n:
            res.append(tuple(cells)); return
        for r in range(len(lam)):
            if shape[r] < lam[r] and (r == 0 or shape[r - 1] > shape[r]):
                shape[r] += 1
                cells.append((r, shape[r] - 1))
                rec(shape, cells)
                cells.pop(); shape[r] -= 1

    rec([0] * len(lam), [])
    return res


def perm_sign(p):
    s = 1; seen = [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]:
                seen[j] = True; j = p[j]; L += 1
            if L % 2 == 0: s = -s
    return s


def polytabloid(T, lam):
    """T: tuple pos[k] = (row, col).  Returns dict word -> sign, word[k] = row of entry k in sigma.T,
    sigma in the column group."""
    n = len(T)
    ncols = lam[0]
    cols = [[k for k in range(n) if T[k][1] == c] for c in range(ncols)]
    # rows occupied in column c are 0..len-1 ; a column permutation reassigns rows among the entries
    out = defaultdict(int)
    perm_lists = [list(itertools.permutations(range(len(col)))) for col in cols]
    for choice in itertools.product(*perm_lists):
        word = [0] * n; sgn = 1
        for col, pi in zip(cols, choice):
            # entries of col sorted by original row
            ents = sorted(col, key=lambda k: T[k][0])
            for idx, k in enumerate(ents):
                word[k] = pi[idx]
            sgn *= perm_sign(pi)
        out[tuple(word)] += sgn
    return out


def specht_matrix(lam):
    words = sorted(set(itertools.permutations([i for i, l in enumerate(lam) for _ in range(l)])))
    widx = {w: i for i, w in enumerate(words)}
    T = syts(lam)
    E = np.zeros((len(T), len(words)), dtype=np.int64)
    for r, t in enumerate(T):
        for w, s in polytabloid(t, lam).items():
            E[r, widx[w]] += s
    return words, E


def class_rep(rho, n):
    """a permutation (as tuple, image of position) with cycle type rho"""
    p = list(range(n)); pos = 0
    for L in rho:
        for i in range(L):
            p[pos + i] = pos + (i + 1) % L
        pos += L
    return tuple(p)


def rref_mod(Mat, p=P):
    Mat = Mat % p
    rows, cols = Mat.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows: break
        nz = np.nonzero(Mat[r:, c])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]
        if pr != r: Mat[[r, pr]] = Mat[[pr, r]]
        inv = pow(int(Mat[r, c]), p - 2, p)
        Mat[r] = (Mat[r] * inv) % p
        col = Mat[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            Mat[nzr] = (Mat[nzr] - np.outer(col[nzr], Mat[r])) % p
        piv.append(c)
        r += 1
    return Mat[:r], piv


def refine(lam, mu, omega, want_basis=False):
    """returns dict M -> dict nu -> multiplicity  (M as tuple of tuples)"""
    n = sum(lam)
    a, b = len(lam), len(mu)
    wA, EA = specht_matrix(lam)
    wB, EB = specht_matrix(mu)
    NA, NB = len(wA), len(wB)
    H = np.kron(EA, EB)  # rows (S,T), columns (iA, iB) -> iA*NB+iB
    # block of each column
    def Mof(u, v):
        M = [[0] * b for _ in range(a)]
        for x, y in zip(u, v): M[x][y] += 1
        return tuple(tuple(r) for r in M)
    colM = [Mof(u, v) for u in wA for v in wB]
    wt = {}
    for M in set(colM):
        wt[M] = sum(omega(i + 1, j + 1) * M[i][j] for i in range(a) for j in range(b))
    vals = sorted(wt.values())
    assert len(set(vals)) == len(vals), "omega not generic on these matrices"
    order = sorted(range(NA * NB), key=lambda c: -wt[colM[c]])
    R, piv = rref_mod(H[:, order].copy())
    assert R.shape[0] == H.shape[0], "Specht tensor basis not independent?"
    # group pivots by block
    blocks = defaultdict(list)   # M -> list of (row index, sorted col index)
    for r, c in enumerate(piv):
        blocks[colM[order[c]]].append((r, c))
    # positions of columns in sorted order, per block
    inv_order = {}
    for sc, c in enumerate(order): inv_order[c] = sc
    classes = list(partitions(n))
    reps = {rho: class_rep(rho, n) for rho in classes}
    aidx = {w: i for i, w in enumerate(wA)}
    bidx = {w: i for i, w in enumerate(wB)}
    res = {}
    bases = {}
    for M, pr in blocks.items():
        chars = {}
        for rho in classes:
            sg = reps[rho]
            tr = 0
            for (r, sc) in pr:
                c = order[sc]
                u, v = wA[c // NB], wB[c % NB]
                # sigma acts on vectors by moving positions: (sigma.w)[sg[k]] = w[k].  The row r is fixed up to
                # the action; trace = sum_r (sigma . row_r)[pivot_r] = sum_r row_r[sigma^{-1} . pivot_r]
                u2 = tuple(u[sg[k]] for k in range(n)); v2 = tuple(v[sg[k]] for k in range(n))
                c2 = aidx[u2] * NB + bidx[v2]
                tr += int(R[r, inv_order[c2]])
            tr %= P
            if tr > P // 2: tr -= P
            chars[rho] = tr
        dec = {}
        for nu in classes:
            num = sum(chi(nu, rho) * chars[rho] * (zee((1,) * n) // zee(rho)) for rho in classes)
            den = zee((1,) * n)
            assert num % den == 0, ("non-integral multiplicity", lam, mu, M, nu, num, den)
            m = num // den
            assert m >= 0, ("negative multiplicity", lam, mu, M, nu, m)
            if m: dec[nu] = m
        assert sum(chi(nu, (1,) * n) * m for nu, m in dec.items()) == len(pr)
        res[M] = dec
        if want_basis:
            bases[M] = (pr, )
    # check against Kronecker coefficients
    tot = defaultdict(int)
    for M, dec in res.items():
        for nu, m in dec.items(): tot[nu] += m
    for nu in classes:
        assert tot.get(nu, 0) == kron(lam, mu, nu), ("sum mismatch", lam, mu, nu, tot.get(nu, 0), kron(lam, mu, nu))
    return res


def omega_std(i, j, K=10**6, seed=1):
    rnd = random.Random(seed * 1000003 + i * 1009 + j)
    return K * i * j + rnd.randrange(1000)


def fmt_dec(dec):
    return " + ".join((f"{m}*" if m > 1 else "") + "s" + "".join(map(str, nu)) for nu, m in sorted(dec.items(), reverse=True))


if __name__ == "__main__":
    nmin, nmax, maxrows = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    om = lambda i, j: omega_std(i, j, seed=seed)
    allres = {}
    for n in range(nmin, nmax + 1):
        parts = [p for p in partitions(n) if len(p) <= maxrows]
        for lam in parts:
            for mu in parts:
                if mu > lam: continue
                res = refine(lam, mu, om)
                allres[(lam, mu)] = res
                print(f"== {lam} {mu}", flush=True)
                for M in sorted(res, reverse=True):
                    print("   ", M, " : ", fmt_dec(res[M]))
    with open(f"qm_{nmin}_{nmax}_{maxrows}_s{seed}.pkl", "wb") as f:
        pickle.dump(allres, f)
