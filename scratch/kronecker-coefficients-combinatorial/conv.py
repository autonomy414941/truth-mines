# Experiment: "conversion rule" candidate for Kronecker coefficients.
# SSYT T of shape nu in the alphabet of pairs (i,k), i in [a] (U-letter), k in [b] (W-letter).
# Order A: k-major.  Order B: i-major.
# U-crystal on A-tableaux (tensor over colors k of skew tableaux), W-crystal on B-tableaux.
# Conversion A->B by the Lascoux-Schutzenberger (crystal Weyl group) action.
import sys, itertools
from kron import *

def reading_word(T):
    w = []
    for row in reversed(T):
        w.extend(row)
    return w

def fill_from_word(shape, w):
    T = []; pos = 0
    for r in reversed(range(len(shape))):
        T.append(list(w[pos:pos + shape[r]])); pos += shape[r]
    T.reverse()
    return T

def reflect(w, i):
    """Crystal reflection s_i on a word (list); matching: letter i+1 = '(' matches an i to its right."""
    stack = []          # indices of unmatched (i+1)
    unm_i = []          # indices of unmatched i
    for idx, x in enumerate(w):
        if x == i + 1:
            stack.append(idx)
        elif x == i:
            if stack: stack.pop()
            else: unm_i.append(idx)
    # unmatched: i's (unm_i) all to the left of unmatched (i+1)'s (stack)
    allidx = unm_i + stack
    r, s = len(unm_i), len(stack)
    w = list(w)
    for t, idx in enumerate(allidx):
        w[idx] = i if t < s else i + 1
    return w

def is_ssyt(T):
    for r, row in enumerate(T):
        for c in range(len(row)):
            if c > 0 and row[c - 1] > row[c]: return False
            if r > 0 and T[r - 1][c] >= row[c]: return False
    return True

def weyl_action(T, perm_target):
    """Apply S_pi to tableau T (entries in 1..N), where pi is given as list: pi[p-1] = image of position p.
    Result has weight wt'[pi(p)] = wt[p].  We realize by sorting network (bubble sort)."""
    shape = [len(r) for r in T]
    w = reading_word(T)
    # current arrangement: position q currently holds the 'original index' lab[q]
    N = len(perm_target)
    # we want original index p to end at position pi(p). Maintain arr[q] = target position of the content now at q.
    arr = list(perm_target)  # arr[q-1] = target of what is at position q
    # bubble sort arr with adjacent swaps; each swap at positions (q,q+1) applies reflect s_q
    changed = True
    while changed:
        changed = False
        for q in range(N - 1):
            if arr[q] > arr[q + 1]:
                arr[q], arr[q + 1] = arr[q + 1], arr[q]
                w = reflect(w, q + 1)
                changed = True
    return fill_from_word(shape, w)

def yamanouchi_suffix(word, start=None):
    """All suffixes dominant (#i >= #(i+1)); letters 1.."""
    cnt = {}
    for x in reversed(word):
        cnt[x] = cnt.get(x, 0) + 1
        if x > 1 and cnt.get(x - 1, 0) < cnt[x]: return False
    return True

def skew_ssyt_fillings(cells_by_row, maxletter, content):
    """Enumerate SSYT fillings of a skew shape given as dict row -> list of columns (sorted),
    with exact content (tuple len maxletter). Yields dict (r,c)->letter."""
    cells = []
    for r in sorted(cells_by_row):
        for c in cells_by_row[r]:
            cells.append((r, c))
    cellset = set(cells)
    filling = {}
    content = list(content)
    def rec(idx):
        if idx == len(cells):
            if all(x == 0 for x in content): yield dict(filling)
            return
        r, c = cells[idx]
        lo = 1
        if (r, c - 1) in cellset: lo = max(lo, filling[(r, c - 1)])
        if (r - 1, c) in cellset: lo = max(lo, filling[(r - 1, c)] + 1)
        for x in range(lo, maxletter + 1):
            if content[x - 1] > 0:
                content[x - 1] -= 1
                filling[(r, c)] = x
                yield from rec(idx + 1)
                content[x - 1] += 1
                del filling[(r, c)]
    yield from rec(0)

def chains(nu, sizes):
    """Chains of partitions 0 = nu0 < nu1 < ... < nub = nu with |nu_k/nu_{k-1}| = sizes[k-1]."""
    def sub(mu, size):
        # partitions contained in mu of given size
        def rec(i, prev, rem, acc):
            if i == len(mu):
                if rem == 0: yield tuple(acc)
                return
            for x in range(min(prev, mu[i], rem), -1, -1):
                yield from rec(i + 1, x, rem - x, acc + [x])
        yield from rec(0, 10**9, size, [])
    def rec(k, cur):
        if k == 0:
            if sum(cur) == 0: yield [cur]
            return
        for inner in sub(cur, sum(cur) - sizes[k - 1]):
            for ch in rec(k - 1, inner):
                yield ch + [cur]
    yield from rec(len(sizes), tuple(nu))

def uhw_tableaux(nu, lam, mu, a, b):
    """A-order tableaux of shape nu: color k occupies nu_k/nu_{k-1} (|.| = mu_k), U-letters with total content lam,
    and U-word w(T^(b))...w(T^(1)) Yamanouchi.  Yields T as list of rows with entries (i,k)."""
    mu = list(mu) + [0] * (b - len(mu))
    lam = list(lam) + [0] * (a - len(lam))
    for ch in chains(nu, mu):
        # ch[0] = empty,..., ch[b] = nu
        def rec(k, content_so_far, partial):
            if k == b + 1:
                if list(content_so_far) == lam: yield dict(partial)
                return
            inner, outer = ch[k - 1], ch[k]
            cells_by_row = {}
            for r in range(len(outer)):
                lo = inner[r] if r < len(inner) else 0
                if outer[r] > lo:
                    cells_by_row[r] = list(range(lo, outer[r]))
            ncell = sum(len(v) for v in cells_by_row.values())
            if ncell == 0:
                yield from rec(k + 1, content_so_far, partial)
                return
            # enumerate all contents: do by enumerating fillings with letters up to a, checking lattice condition
            for cont in compositions_bounded(ncell, a, [lam[i] - content_so_far[i] for i in range(a)]):
                for fil in skew_ssyt_fillings(cells_by_row, a, cont):
                    # reading word of this skew tableau: rows bottom to top, left to right
                    word = []
                    for r in sorted(cells_by_row, reverse=True):
                        for c in cells_by_row[r]:
                            word.append(fil[(r, c)])
                    # lattice check: suffixes, starting from content_so_far
                    cnt = list(content_so_far)
                    ok = True
                    for x in reversed(word):
                        cnt[x - 1] += 1
                        if x > 1 and cnt[x - 2] < cnt[x - 1]:
                            ok = False; break
                    if not ok: continue
                    newp = dict(partial)
                    for (r, c), x in fil.items():
                        newp[(r, c)] = (x, k)
                    yield from rec(k + 1, tuple(cnt), newp)
        for fil in rec(1, tuple([0] * a), {}):
            T = [[fil[(r, c)] for c in range(nu[r])] for r in range(len(nu))]
            yield T

def compositions_bounded(total, parts, bounds):
    def rec(i, rem, acc):
        if i == parts:
            if rem == 0: yield tuple(acc)
            return
        for x in range(min(rem, bounds[i]), -1, -1):
            yield from rec(i + 1, rem - x, acc + [x])
    yield from rec(0, total, [])

def convert_A_to_B(T, a, b):
    """T entries (i,k). Returns B-order tableau with entries (i,k)."""
    idxA = lambda i, k: (k - 1) * a + i
    idxB = lambda i, k: (i - 1) * b + k
    N = a * b
    TA = [[idxA(i, k) for (i, k) in row] for row in T]
    pi = [0] * N
    for i in range(1, a + 1):
        for k in range(1, b + 1):
            pi[idxA(i, k) - 1] = idxB(i, k)
    TB = weyl_action(TA, pi)
    assert is_ssyt(TB)
    inv = {}
    for i in range(1, a + 1):
        for k in range(1, b + 1):
            inv[idxB(i, k)] = (i, k)
    return [[inv[x] for x in row] for row in TB]

def w_word_B(TB, a):
    """W-word of a B-order tableau: w(T_(a)) ... w(T_(1)), each the reading word (rows bottom to top) of the i-block, letters k."""
    word = []
    for i in range(a, 0, -1):
        for row in reversed(TB):
            for (ii, k) in row:
                if ii == i: word.append(k)
    return word

def u_word_A(T, b):
    word = []
    for k in range(b, 0, -1):
        for row in reversed(T):
            for (i, kk) in row:
                if kk == k: word.append(i)
    return word

if __name__ == "__main__":
    n = int(sys.argv[1])
    bad = 0; tot = 0
    for nu in partitions(n):
        for lam in partitions(n):
            for mu in partitions(n):
                a, b = max(len(lam), 1), max(len(mu), 1)
                cnt = 0; cntU = 0
                for T in uhw_tableaux(nu, lam, mu, a, b):
                    cntU += 1
                    TB = convert_A_to_B(T, a, b)
                    if yamanouchi_suffix(w_word_B(TB, a)):
                        cnt += 1
                g = kron(lam, mu, nu)
                tot += 1
                if cnt != g:
                    bad += 1
                    print("MISMATCH nu=%s lam=%s mu=%s rule=%d g=%d (UHW count %d)" % (nu, lam, mu, cnt, g, cntU))
    print("n=%d triples=%d mismatches=%d" % (n, tot, bad))
