# Highest weight vectors of GL_a x GL_b x GL_c in Sym^n(C^a (x) C^b (x) C^c), leading monomials w.r.t. weight orders.
import itertools, sys, time, random
import numpy as np
from kron import *

P = 2147483647  # 2^31 - 1

def tables_with_margins(dims, margs):
    """All tables (tuples indexed by cells in lex order) with given three 1-margins."""
    a, b, c = dims
    lam, mu, nu = margs
    n = sum(lam)
    cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
    res = []
    rem = [list(lam), list(mu), list(nu)]
    cur = [0] * len(cells)
    def rec(idx):
        if idx == len(cells):
            if all(x == 0 for x in rem[0]) and all(x == 0 for x in rem[1]) and all(x == 0 for x in rem[2]):
                res.append(tuple(cur))
            return
        i, j, k = cells[idx]
        mx = min(rem[0][i], rem[1][j], rem[2][k])
        # pruning: last cell in a line must absorb the remainder
        lo = 0
        if j == b - 1 and k == c - 1:
            # last cell with this i
            lo = rem[0][i]
            if lo > mx: return
        for x in range(mx, lo - 1, -1):
            cur[idx] = x
            rem[0][i] -= x; rem[1][j] -= x; rem[2][k] -= x
            rec(idx + 1)
            rem[0][i] += x; rem[1][j] += x; rem[2][k] += x
        cur[idx] = 0
    rec(0)
    return cells, res

def nullspace_mod(M, p=P):
    """Nullspace of integer matrix M (rows x cols) mod p. Returns array of basis vectors (rows)."""
    M = M.copy() % p
    rows, cols = M.shape
    pivcols = []
    r = 0
    for cidx in range(cols):
        if r >= rows: break
        nz = np.nonzero(M[r:, cidx])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]
        if pr != r:
            M[[r, pr]] = M[[pr, r]]
        inv = pow(int(M[r, cidx]), p - 2, p)
        M[r] = (M[r] * inv) % p
        others = np.nonzero(M[:, cidx])[0]
        for o in others:
            if o != r:
                M[o] = (M[o] - M[o, cidx] * M[r]) % p
        pivcols.append(cidx)
        r += 1
    free = [cidx for cidx in range(cols) if cidx not in set(pivcols)]
    basis = np.zeros((len(free), cols), dtype=np.int64)
    for bi, f in enumerate(free):
        basis[bi, f] = 1
        for ri, pc in enumerate(pivcols):
            basis[bi, pc] = (-M[ri, f]) % p
    return basis

def hw_space(dims, margs):
    """Basis (mod p) of the space of highest weight vectors of the given weight. Returns (cells, tables, basis)."""
    cells, tabs = tables_with_margins(dims, margs)
    if not tabs:
        return cells, tabs, np.zeros((0, 0), dtype=np.int64)
    index = {t: i for i, t in enumerate(tabs)}
    cellidx = {cl: i for i, cl in enumerate(cells)}
    rowsblocks = []
    for d in range(3):
        for r in range(dims[d] - 1):
            # raising operator: move a unit from row r+1 to row r in direction d
            tm = [list(m) for m in margs]
            tm[d][r] += 1; tm[d][r + 1] -= 1
            if tm[d][r + 1] < 0: continue
            _, ttabs = tables_with_margins(dims, tuple(tuple(m) for m in tm))
            if not ttabs: continue
            tindex = {t: i for i, t in enumerate(ttabs)}
            block = np.zeros((len(ttabs), len(tabs)), dtype=np.int64)
            for col, t in enumerate(tabs):
                for cl in cells:
                    if cl[d] == r + 1 and t[cellidx[cl]] > 0:
                        cl2 = list(cl); cl2[d] = r
                        t2 = list(t)
                        t2[cellidx[cl]] -= 1
                        t2[cellidx[tuple(cl2)]] += 1
                        block[tindex[tuple(t2)], col] += t[cellidx[cl]]
            rowsblocks.append(block)
    if not rowsblocks:
        return cells, tabs, np.eye(len(tabs), dtype=np.int64)
    M = np.vstack(rowsblocks)
    return cells, tabs, nullspace_mod(M)

def leading_monomials(tabs, basis, omega, tiebreak=None, p=P):
    """Leading monomials (as tables) of the space spanned by basis rows, w.r.t. weight vector omega (dict idx->weight)
    with ties broken by tiebreak (a second weight vector) and then lexicographically."""
    if basis.shape[0] == 0: return []
    def key(t):
        w = sum(o * x for o, x in zip(omega, t))
        w2 = sum(o * x for o, x in zip(tiebreak, t)) if tiebreak is not None else 0
        return (w, w2, t)
    order = sorted(range(len(tabs)), key=lambda i: key(tabs[i]), reverse=True)
    M = basis[:, order].copy() % p
    rows, cols = M.shape
    r = 0; piv = []
    for cidx in range(cols):
        if r >= rows: break
        nz = np.nonzero(M[r:, cidx])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]
        if pr != r: M[[r, pr]] = M[[pr, r]]
        inv = pow(int(M[r, cidx]), p - 2, p)
        M[r] = (M[r] * inv) % p
        for o in np.nonzero(M[:, cidx])[0]:
            if o != r: M[o] = (M[o] - M[o, cidx] * M[r]) % p
        piv.append(cidx); r += 1
    return [tabs[order[c]] for c in piv]

def dominant_weights(dims, n):
    a, b, c = dims
    for lam in partitions(n):
        if len(lam) > a: continue
        for mu in partitions(n):
            if len(mu) > b: continue
            for nu in partitions(n):
                if len(nu) > c: continue
                yield (lam + (0,) * (a - len(lam)), mu + (0,) * (b - len(mu)), nu + (0,) * (c - len(nu)))

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    N = int(sys.argv[2])
    t0 = time.time()
    tot = 0
    for n in range(1, N + 1):
        for margs in dominant_weights(dims, n):
            g = kron(strip := tuple(x for x in margs[0] if x), tuple(x for x in margs[1] if x), tuple(x for x in margs[2] if x))
            cells, tabs, basis = hw_space(dims, margs)
            assert basis.shape[0] == g, (margs, basis.shape, g)
            tot += g
        print("n=%d ok, cumulative HWV count %d, %.1fs" % (n, tot, time.time() - t0), flush=True)
