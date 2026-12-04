from fractions import Fraction as F
from itertools import permutations
import sys

WEIGHTS = ((1, 1, 1, 2, 2, 3), (1, 1, 1, 1, 1, 3, 3, 5))
LO, HI, STEPS, REFINE, CAP = F(0), F(16), 22, 20, 202
failures = []


def check(name, ok):
    print("PASS" if ok else "FAIL", name)
    if not ok:
        failures.append(name)


def orderings(w):
    """Distinct cyclic orderings up to rotation and reflection (canonical = lexicographic min)."""
    canon = lambda s: min(t[r:] + t[:r] for t in (s, s[::-1]) for r in range(len(s)))
    return sorted({canon(p) for p in permutations(w)})


def adj(seq, neg):
    """Cycle adjacency: edge i joins i and i+1; the closing edge (n-1, 0) is negated if neg."""
    n = len(seq)
    A = [[F(0)] * n for _ in range(n)]
    for i, x in enumerate(seq):
        j = (i + 1) % n
        A[i][j] = A[j][i] = -F(x) if neg and j == 0 else F(x)
    return A


def shifted(A, t):
    """p*I - q*A for t = p/q, a fraction-free positive multiple of tI - A."""
    p, q = t.numerator, t.denominator
    return [[(p if i == j else 0) - q * a for j, a in enumerate(row)] for i, row in enumerate(A)]


def below(A, t):
    """lambda_max(A) < t iff every leading principal minor of p*I - q*A is > 0 (Bareiss pivots)."""
    M, prev, n = shifted(A, t), 1, len(A)
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) / prev
        prev = piv
    return True


def det(M):
    M, d = [row[:] for row in M], F(1)
    for k in range(len(M)):
        p = next((i for i in range(k, len(M)) if M[i][k]), None)
        if p is None:
            return F(0)
        if p != k:
            M[k], M[p], d = M[p], M[k], -d
        d *= M[k][k]
        for i in range(k + 1, len(M)):
            f = M[i][k] / M[k][k]
            M[i] = [a - f * b for a, b in zip(M[i], M[k])]
    return d


def charpoly(A):
    """A monic degree-n characteristic polynomial is fixed by its values at n+1 integers."""
    return tuple(det(shifted(A, F(k))) for k in range(len(A) + 1))


def bisect(A, lo, hi, steps):
    """Keeps the invariant lo <= lambda_max(A) < hi."""
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if below(A, mid) else (mid, hi)
    return lo, hi


def solve(w, neg):
    """Return (winners, intervals, H, margin): lambda_winner < H <= H + margin <= lambda_loser."""
    mats = {o: adj(o, neg) for o in orderings(w)}
    if any(below(A, LO) or not below(A, HI) for A in mats.values()):
        return None
    poly = {o: charpoly(A) for o, A in mats.items()}
    iv = {o: bisect(A, LO, HI, STEPS) for o, A in mats.items()}
    for _ in range(STEPS, CAP, REFINE):
        H = min(hi for _, hi in iv.values())
        wins = [o for o in iv if iv[o][0] < H]
        losers = [o for o in iv if iv[o][0] >= H]
        refine = wins
        if len({poly[o] for o in wins}) == 1:  # equal char polys => exactly equal lambda_max
            if not losers:
                return wins, iv, H, None
            margin = min(iv[o][0] for o in losers) - H
            if margin > 0:
                return wins, iv, H, margin
            refine = wins + [o for o in losers if iv[o][0] == H]
        for o in refine:
            iv[o] = bisect(mats[o], *iv[o], REFINE)
    return None


eps = F(1, 2 ** STEPS)
for n in (6, 8):
    pos, neg = adj((1,) * n, False), adj((1,) * n, True)
    check(f"flat C{n}: all-equal weights give exactly one ordering", len(orderings((1,) * n)) == 1)
    check(f"C{n}+ equality: det(2I-A) == 0, lambda_max not < 2, lambda_max < 2 + 2^-{STEPS}",
          det(shifted(pos, F(2))) == 0 and not below(pos, F(2)) and below(pos, 2 + eps))
    _, hi = bisect(neg, LO, HI, STEPS)
    check(f"C{n}- strict upper: det(2I-A) != 0 and certified lambda_max < {hi} < 2",
          det(shifted(neg, F(2))) != 0 and hi < 2)

for w in WEIGHTS:
    win = {}
    for neg in (False, True):
        label = f"{w} {'single-negative' if neg else 'positive'}"
        res = solve(w, neg)
        check(f"{label}: minimizer set resolved exactly", res is not None)
        if res is None:
            continue
        wins, iv, H, margin = res
        win[neg] = set(wins)
        for o in wins:
            print(f"  minimizer {o}: lambda_max in [{iv[o][0]}, {iv[o][1]})  ~{float(iv[o][0]):.9f}")
        if margin is None:
            continue
        d = F(1)
        while 8 * d > margin:  # perturbation budget: sup-norm d with 8d <= margin
            d /= 2
        check(f"{label}: margin {margin} > 4 * sup-norm {d} > 0", margin > 4 * d > 0)
        p = [d * (i + 1) / len(w) for i in range(len(w))]  # distinct per-edge shifts, sup = d
        s = (HI / d).numerator.bit_length()  # bisection width <= d / 2
        wp = bisect(adj([x + e for x, e in zip(wins[0], p)], neg), LO, HI, s)
        sep = all(wp[1] <= bisect(adj([x - e for x, e in zip(o, p)], neg), LO, HI, s)[0]
                  for o in iv if o not in win[neg])
        check(f"{label}: perturbed winner (+p) stays below every perturbed loser (-p)", sep)
    if len(win) == 2:
        check(f"{w}: positive and single-negative minimizer sets are disjoint",
              win[False].isdisjoint(win[True]))

print("ALL CHECKS PASS" if not failures else f"{len(failures)} CHECK(S) FAILED")
sys.exit(1 if failures else 0)
