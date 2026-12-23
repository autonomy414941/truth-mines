# Conjectural explicit rule for the pieces A0[M], format 3 x 3 x 2 (lambda, mu with <= 3 rows, nu with <= 2 rows).
# predicted character of A0[M] = q^(#brackets) * prod over blocks of Gaussian binomials [m + r choose r]_q.
import sys, pickle
from functools import lru_cache
from kron import partitions, kron
from supp_test import contingency

def qbinom(n, k):
    """Gaussian binomial as coefficient list"""
    if k < 0 or k > n: return [0]
    # product formula via DP: number of partitions in k x (n-k) box by size
    m = n - k
    poly = [1]
    # multiply by (1-q^{m+i})/(1-q^i), i=1..k  using exact polynomial arithmetic
    for i in range(1, k + 1):
        # multiply by (1 - q^{m+i})
        new = poly + [0] * (m + i)
        for t, cf in enumerate(poly): new[t + m + i] -= cf
        # divide by (1 - q^i)
        for t in range(i, len(new)): new[t] += new[t - i]
        while len(new) > 1 and new[-1] == 0: new.pop()
        poly = new
    return poly

def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): out[i + j] += x * y
    return out

def piece(M):
    """returns None if M not in the conjectural support, else (nbrackets, blocks) with blocks = list of (r, m).
    Version 2: brackets P^p Q^q [22,23]^bh [22,32]^bv [11,23]^ch [11,32]^cv [23,33]^u [32,33]^v."""
    if M[0][2] or M[2][0]: return None
    q, p = M[0][1], M[1][0]
    al = M[0][0] - p - q
    d, e, g, h = M[1][1], M[1][2], M[2][1], M[2][2]
    if al < 0 or d > al: return None
    bh, bv = max(0, e - q), max(0, g - p)
    ch, cv = max(0, d + e - al - q), max(0, d + g - al - p)
    sh, sv = max(0, q - e), max(0, p - g)
    r11 = al - ch - cv
    r22 = d - bh - bv
    r23, r32 = e - bh - ch, g - bv - cv
    if min(r11, r22, r23, r32) < 0: return None
    nbr = p + q + bh + bv + ch + cv
    # level 3
    Hp = max(0, h - r22)
    u, v = max(0, Hp - sv), max(0, Hp - sh)
    y = Hp - u - v
    if y < 0 or u > r23 or v > r32: return None
    r23 -= u; r32 -= v
    nbr += u + v
    r33 = h - u - v
    sym12 = (r11 == r22 and r22 > 0)
    sym23 = (r33 == r22 and r33 > 0 and sh - y - u == 0 and sv - y - v == 0)
    blocks = []
    if r23: blocks.append((1, r23))
    if r32: blocks.append((1, r32))
    if sym12 and sym23:
        blocks.append((3, r11))
    elif sym12:
        blocks.append((2, r11))
        if r33: blocks.append((1, r33))
    elif sym23:
        if r11: blocks.append((1, r11))
        blocks.append((2, r22))
    else:
        for r in (r11, r22, r33):
            if r: blocks.append((1, r))
    return nbr, blocks

def piece_char(M, n):
    pc = piece(M)
    if pc is None: return None
    nbr, blocks = pc
    poly = [1]
    for r, m in blocks: poly = pmul(poly, qbinom(m + r, r))
    out = [0] * (n + 1)
    for i, cf in enumerate(poly): out[i + nbr] += cf
    return out

def exact_char(lam, mu, n):
    """coefficients a_k of (s_lam * s_mu)(1,q)"""
    out = [0] * (n + 1)
    for k in range(n // 2 + 1):
        nu = (n - k, k) if k else (n,)
        gk = kron(lam, mu, nu)
        if gk:
            for t in range(k, n - k + 1): out[t] += gk
    return out

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "pieces":
        res = pickle.load(open(sys.argv[2], 'rb'))
        bad = 0
        for M in sorted(res):
            n = sum(map(sum, M))
            pc = piece_char(M, n)
            if pc != list(res[M]):
                bad += 1
                if bad <= 20: print("PIECE MISMATCH", M, "pred", pc, "actual", list(res[M]), piece(M))
        print("pieces compared:", len(res), "mismatches:", bad)
    else:
        nmin, nmax = int(sys.argv[2]), int(sys.argv[3])
        for n in range(nmin, nmax + 1):
            bad = tot = 0
            P3 = [l for l in partitions(n) if len(l) <= 3]
            for lam in P3:
                for mu in P3:
                    if mu > lam: continue
                    L = lam + (0,) * (3 - len(lam)); Mu = mu + (0,) * (3 - len(mu))
                    pred = [0] * (n + 1)
                    for M in contingency(L, Mu):
                        pc = piece_char(M, n)
                        if pc:
                            for i, cf in enumerate(pc): pred[i] += cf
                    ex = exact_char(lam, mu, n)
                    tot += 1
                    if pred != ex:
                        bad += 1
                        if bad <= 6: print("  TOTAL MISMATCH n=%d" % n, lam, mu, "pred", pred, "exact", ex)
            print("n=%d: pairs %d, mismatches %d" % (n, tot, bad), flush=True)
