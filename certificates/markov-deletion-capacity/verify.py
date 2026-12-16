"""Directed proof of a high-deletion rate. No floating-point operations."""

import argparse
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

# Input runs have Poisson means LAMBDA * length.
LAMBDA = F(21, 200)
LENGTH = (18, 64, 129, 219, 341, 519, 724)
P = (
    (61734, 21122, 11049, 4408, 1395, 262, 30),
    (49725, 29261, 13368, 5594, 1714, 303, 35),
    (52714, 27053, 12917, 5337, 1647, 298, 34),
    (51708, 27759, 13111, 5416, 1672, 300, 34),
    (52358, 27319, 12978, 5359, 1654, 298, 34),
    (53651, 26348, 12820, 5228, 1629, 291, 33),
    (51708, 27759, 13111, 5416, 1672, 300, 34),
)
DEN = 100000
K = range(len(LENGTH))
S = 1 << 96
DEPTH = 6
LIMIT = 208
HORIZON = 22
UNIT = 1 << 56
TABLE = 4096


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def up(x, d):
    return -(-x // d)


def ln_bounds(n):
    """ln(n / TABLE), TABLE <= n <= 2 TABLE. atanh argument <= 1/3."""
    t = F(n - TABLE, n + TABLE)
    p = t
    s = 0
    for i in range(18):
        s += 2*p / (2*i+1)
        p *= t*t
    return s, s + 2*p / (37*(1-t*t))


def tables():
    lo, hi = ln_bounds(2*TABLE)
    logs = []
    for n in range(TABLE, 2*TABLE):
        a, b = ln_bounds(n)
        logs.append((UNIT*a//hi, up(UNIT*b, lo)))
    return logs, UNIT//hi, up(UNIT, lo)


LOGS, INV_LO, INV_HI = tables()


def xlog(x, upper):
    """Bound UNIT * x * log2(x), including x = 0."""
    if not x:
        return 0
    e = x.bit_length() - 1
    n = (x*TABLE) >> e
    base = n << e
    rem = x*TABLE - base
    left, right = LOGS[n-TABLE]
    # rem / (base+rem) <= ln(1+rem/base) <= rem/base
    if upper:
        return x * (e*UNIT + right + up(INV_HI*rem, base))
    return x * (e*UNIT + left + INV_LO*rem//(base+rem))


def entropy(row, upper=False):
    """Homogeneous entropy, scaled by UNIT relative to the integer row."""
    return xlog(sum(row), upper) - sum(xlog(x, not upper) for x in row)


def exponential():
    """Lower and upper bounds on exp(-LAMBDA) at high internal precision."""
    require(0 < LAMBDA < 1, "alternating series")
    s = term = F(1)
    for i in range(1, 161):
        term *= -LAMBDA / i
        s += term
    return (s-term)*BIG//1, up(s*BIG, 1)


BIG = 1 << 1152
EXP_LO, EXP_HI = exponential()


@cache
def poisson(n):
    """Both endpoints at scale S for counts 0,...,LIMIT."""
    a = b = BIG
    for j in range(n.bit_length()-1, -1, -1):
        a, b = a*a//BIG, up(b*b, BIG)
        if (n >> j) & 1:
            a, b = a*EXP_LO//BIG, up(b*EXP_HI, BIG)
    lo, hi = [], []
    for q in range(LIMIT+1):
        lo.append(a*S//BIG)
        hi.append(up(b*S, BIG))
        num, den = n*LAMBDA.numerator, (q+1)*LAMBDA.denominator
        a, b = a*num//den, up(b*num, den)
    return lo, hi


Z = [poisson(n)[0][0] for n in LENGTH]
ZU = [poisson(n)[1][0] for n in LENGTH]


@cache
def emit(x, extra):
    """R(x, extra) for q=1,...,LIMIT. The first run must be positive."""
    total = poisson(LENGTH[x]+extra)[0]
    other = poisson(extra)[1]
    return [max(0, total[q] - up(ZU[x]*other[q], S)) for q in range(1, LIMIT+1)]


def stationary():
    """Solve pi P = pi over Q. Verify the solution directly."""
    require(len(P) == len(K) and all(len(row) == len(K) and min(row) > 0
                                    and sum(row) == DEN for row in P), "transition law")
    a = [[F(P[i][j], DEN) - int(i == j) for i in K] + [F(0)] for j in K]
    a[-1] = [F(1)] * (len(K)+1)
    for i in K:
        a[i] = [x/a[i][i] for x in a[i]]
        for j in K:
            if j != i:
                a[j] = [x-y*a[j][i] for x, y in zip(a[j], a[i])]
    pi = [row[-1] for row in a]
    require(sum(pi) == 1 and min(pi) > 0 and
            all(sum(pi[i]*P[i][j] for i in K) == pi[j]*DEN for j in K), "stationarity")
    return pi


def source():
    pi = stationary()
    mean = sum(pi[i]*LENGTH[i] for i in K) * LAMBDA
    # Interval iteration from [0,pi] for u = pi - u Z P.
    lo, hi = [0]*len(K), [up(S*p, 1) for p in pi]
    for _ in range(48):
        vlo = [S*pi[i]//1 - up(hi[i]*ZU[i], S) for i in K]
        vhi = [up(S*pi[i], 1) - lo[i]*Z[i]//S for i in K]
        lo = [sum(vlo[i]*P[i][j] for i in K)//DEN for j in K]
        hi = [up(sum(vhi[i]*P[i][j] for i in K), DEN) for j in K]
    b = [S - up(sum(P[i][x]*ZU[x] for x in K), DEN) for i in K]
    bu = [S - sum(P[i][x]*Z[x] for x in K)//DEN for i in K]
    B = [[sum(P[i][y]*Z[y]*P[y][j] for y in K)//DEN**2 for j in K] for i in K]
    require(min(lo+vlo+b) > 0 and min(Z) >= 0 and max(ZU) < S, "positive endpoints")
    alpha_hi = up(sum(hi[x]*(S-Z[x]) for x in K), S)
    skip_cost = sum(hi[x] * entropy([ZU[x], S-Z[x]], True) for x in K)
    return mean, lo, vlo, b, bu, B, alpha_hi, F(skip_cost, UNIT*S*S)


def group_rows(u, b, B):
    """Submeasure of complete groups. Aggregate paths by extra mean and last state."""
    rows = [[[0]*LIMIT for _ in K] for _ in K]
    mass = cost = 0
    for x in K:
        layer = {(0, x): S}
        for depth in range(DEPTH+1):
            after = defaultdict(int)
            by_length = defaultdict(int)
            for (extra, i), weight in layer.items():
                w = weight*b[i]//S
                by_length[extra] += w
                t = rows[x][i]
                for q, val in enumerate(emit(x, extra)):
                    t[q] += w*val
                if depth < DEPTH:
                    for j in K:
                        after[extra+LENGTH[j], j] += weight*B[i][j]//S
            for extra, w in by_length.items():
                r = emit(x, extra)
                mass += u[x]*w*sum(r)
                cost += u[x]*w*entropy(r, True)
            layer = after
    return rows, F(mass, S**3), F(cost, UNIT*S**3)


def baseline(mean, u, v, b, bu, B, alpha_hi):
    rows, kept, cost = group_rows(u, b, B)
    # The skipped submeasure of (type, count) has mass <= 2^-t.
    delta = F(alpha_hi, S) - kept
    require(0 < delta < 1 and mean <= 7 and alpha_hi <= S, "tail envelope")
    t = (delta.denominator//delta.numerator).bit_length()-1
    cost += F(7+2*t, 1 << t)
    # W[i][j][q] below omits the divisor b_i.
    W = [[[sum(P[i][x]*rows[x][j][q] for x in K)//(DEN*S)
           for q in range(LIMIT)] for j in K] for i in K]
    out = [[sum(W[i][j][q] for j in K)*S//bu[i] for q in range(LIMIT)] for i in K]
    gain = 0
    for i in K:
        for q in range(LIMIT):
            joint = [sum(W[i][j][q]*out[j][r] for j in K) for r in range(LIMIT)]
            gain += v[i]*max(0, entropy(joint))
    return F(gain, S**3*UNIT), cost


# Each array is a sum of pairs m * (1, r) with r on a fixed grid.
D = 1 << 24
BINS = 10
GRID = (0,) + tuple(((D >> 18) << (e+18)) * (BINS+j) // BINS
                    for e in range(-18, 19) for j in range(BINS))
SIZE = len(GRID)
SHORT = 176


def split(row, a, b):
    """Replace (a,b) by a positive sum of grid pairs dominated coordinatewise."""
    if a == 0:
        return
    j = bisect_right(GRID, b*D//a)
    if j == SIZE:
        row[-1] += a
    else:
        lo, hi = GRID[j-1], GRID[j]
        right = (b*D-a*lo)//(hi-lo)
        row[j] += right
        row[j-1] += a-right


def zeros():
    return {(i, j): [0]*SIZE for i in K for j in K}


def first_pairs(u, B):
    """Adjacent first-group skip counts, a=1,...,4 versus a-1."""
    initial = zeros()
    for x in K:
        layer = {(0, x): u[x]}
        for depth in range(4):
            after = defaultdict(int)
            to_y = defaultdict(int)
            for (extra, i), w in layer.items():
                for j in K:
                    to_y[extra, j] += w*P[i][j]//DEN
                    if depth < 3:
                        after[extra+LENGTH[j], j] += w*B[i][j]//S
            for (extra, y), w in to_y.items():
                for l in K:
                    weight = w*P[y][l]//DEN
                    row = initial[y, l]
                    for r, s in zip(emit(x, extra+LENGTH[l])[:SHORT], emit(x, extra)):
                        split(row, weight*Z[y]*r//(S*S), weight*s//S)
            layer = after
    return initial


def terminal(b, B):
    """The first later group with a positive skip count. Split t=1 and t>=2."""
    end = zeros()
    for x, y, l, r in product(K, repeat=4):
        row = end[x, y]
        w = P[y][l]*B[l][r]//DEN
        for extra, wt in [(LENGTH[r], w*b[r]//S)] + [
                (LENGTH[r]+LENGTH[j], w*B[r][j]//S) for j in K]:
            for a, c in zip(emit(l, extra)[:SHORT], emit(x, LENGTH[l]+extra)):
                split(row, wt*a//S, wt*c*Z[y]//(S*S))
    return end


def transitions():
    """When the true group has t=0, sum over all retained observed counts."""
    blocks = []
    for x, y, l in product(K, repeat=3):
        data = [(c, d*Z[y]//S, f) for c, d, f in
                zip(emit(l, 0)[:SHORT], emit(x, LENGTH[l]), emit(x, 0)) if c]
        block = []
        for r in GRID:
            row = [0]*SIZE
            for c, d, f in data:
                split(row, c, d+f*r//D)
            block.append([(i, w*P[y][l]//DEN) for i, w in enumerate(row) if w])
        blocks.append(((x, y), (y, l), block))
    return blocks


def ambiguity(u, b, B):
    end = terminal(b, B)
    blocks = transitions()
    mass = zeros()
    for x, y in mass:
        mass[x, y][0] = b[y]
    for _ in range(HORIZON):
        out = {key: [v*S for v in row] for key, row in end.items()}
        for key, child, block in blocks:
            row = out[key]
            for w, edges in zip(mass[child], block):
                for i, t in edges:
                    row[i] += w*t
        mass = {key: [v//S for v in row] for key, row in out.items()}
    # Contract the two grids against h(1, r*s).
    first = first_pairs(u, B)
    h = [[max(0, entropy((D*D, r*s))) for s in GRID] for r in GRID]
    gain = 0
    for key in mass:
        for w, row in zip(first[key], h):
            if w:
                gain += w*sum(t*m for t, m in zip(row, mass[key]))
    return F(gain, S*S*D*D*UNIT)


def show(label, value):
    units = value*10**12//1
    print(label, f"{units//10**12}.{units%10**12:012d}", flush=True)


THRESHOLD = F(130670, 10**6)


def verify(bound):
    mean, u, v, b, bu, B, alpha_hi, skips = source()
    out, counts = baseline(mean, u, v, b, bu, B, alpha_hi)
    base = (out-counts-skips)/mean
    show("marked rate >=", base)
    gain = ambiguity(u, b, B)/mean
    show("ambiguity credit >=", gain)
    show("normalized rate >=", base + gain)
    require(base + gain > max(bound, THRESHOLD), "normalized capacity threshold")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-rate", type=F, default=THRESHOLD)
    try:
        verify(parser.parse_args().min_rate)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
