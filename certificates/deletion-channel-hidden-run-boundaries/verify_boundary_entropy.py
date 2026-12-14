"""Directed integer certificate for the hidden-boundary PRC coefficient."""
import argparse
from collections import Counter
from fractions import Fraction as F
from math import factorial
from itertools import groupby, product

LENGTHS = (12, 36, 71, 120, 187, 277, 397)
WEIGHTS = (137637854, 68537725, 38773509, 16606658, 5499720, 1215838, 164152)
DEN = 2**28
RATE = F(19, 100)
BASE = F(125150570101, 10**12)
UNIT = 2**224
LOG_UNIT = 2**56
GRID = 1024
CAP = 112


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceiling(n, d):
    return -((-n) // d)


def floor_at(x, scale):
    return (x.numerator * scale) // x.denominator


def ceil_at(x, scale):
    return ceiling(x.numerator * scale, x.denominator)


def exp_negative(x):
    """Odd and even partial sums at a small nonnegative rational x."""
    require(0 <= x <= 1, "exponential argument")
    term = total = F(1)
    for j in range(1, 42):
        term *= -x / j
        total += term
    return total, total - term


def poisson_table():
    elo, ehi = exp_negative(RATE)
    lo, hi = floor_at(elo, UNIT), ceil_at(ehi, UNIT)
    wanted = set(LENGTHS) | {n + LENGTHS[0] for n in LENGTHS}
    table = {}
    left = right = UNIT
    for n in range(1, max(wanted) + 1):
        left = left * lo // UNIT
        right = ceiling(right * hi, UNIT)
        if n in wanted:
            a, b = left, right
            row = [(a, b)]
            for j in range(1, CAP + 1):
                a = a * 19 * n // (100 * j)
                b = ceiling(b * 19 * n, 100 * j)
                row.append((a, b))
            table[n] = row
    return table


def ln_grid(j):
    """Bound ln((GRID+j)/GRID) by the positive atanh series."""
    t = F(j, 2 * GRID + j)
    power = t
    value = F(0)
    for k in range(20):
        value += 2 * power / (2 * k + 1)
        power *= t*t
    return value, value + 2 * power / (41 * (1 - t*t))


def log_tables():
    log_two_lo, log_two_hi = ln_grid(GRID)
    grid = []
    for j in range(GRID):
        lo, hi = ln_grid(j)
        grid.append((floor_at(lo / log_two_hi, LOG_UNIT),
                     ceil_at(hi / log_two_lo, LOG_UNIT)))
    return grid, floor_at(1 / log_two_hi, LOG_UNIT), ceil_at(1 / log_two_lo, LOG_UNIT)


def xlog(x, tables, upper):
    """Integer endpoint for LOG_UNIT*x*log2(x), with 0 log 0 = 0."""
    if x == 0:
        return 0
    grid, inv_lo, inv_hi = tables
    e = x.bit_length() - 1
    scaled = x * GRID
    index = scaled >> e
    base = index << e
    delta = scaled - base
    # delta/scaled <= ln(scaled/base) <= delta/base.
    low, high = grid[index - GRID]
    if upper:
        units = high + ceiling(delta * inv_hi, base)
    else:
        units = low + delta * inv_lo // scaled
    return x * (e * LOG_UNIT + units)


def mutual_lower(a, b, c, tables):
    """Lower endpoint in log units for the two disjoint events."""
    if a == 0 or b == 0:
        return 0
    value = (xlog(a+b+c, tables, False) + xlog(c, tables, False)
             - xlog(a+c, tables, True) - xlog(b+c, tables, True))
    return max(0, value)


def block_credit(h, ell, rows, tables):
    short = LENGTHS[0]
    zlo, zhi = rows[short][0]
    _, hzero = rows[h][0]
    cols = []
    for v in range(1, CAP + 1):
        vl, vr = rows[ell][v]
        excess = max(0, rows[ell+short][v][0] - ceiling(zhi*vr, UNIT))
        cols.append((excess, vl, vr))
    total = 0
    for u in range(2, CAP + 1):
        hul, hur = rows[h][u]
        spill = max(0, rows[h+short][u][0]
                    - ceiling(hzero * rows[short][u][1] + zhi * hur, UNIT))
        first = zlo * hul // UNIT
        second = zlo * spill // UNIT
        neither = ceiling(zhi * zhi * hur, UNIT**2)
        for excess, vl, vr in cols:
            a = first * excess // UNIT
            b = second * vl // UNIT
            c = ceiling(neither * vr, UNIT)
            total += mutual_lower(a, b, c, tables)
    return F(total, UNIT * LOG_UNIT)


def class_counts(h, s, ell, u, v):
    """Enumerate four run counts at fixed output, omitting their common factor."""
    masses = [F(0)] * 4
    for k, i, j in product(range(1, u+1), range(v+1), range(u+1)):
        last = v-i
        if k+j != u:
            continue
        output = "1"*k + "0"*i + "1"*j + "0"*last
        if output != "1"*u + "0"*v:
            continue
        weight = F(h**k * s**(i+j) * ell**last,
                   factorial(k)*factorial(i)*factorial(j)*factorial(last))
        masses[int(i > 0) + 2*int(k < u)] += weight
    return masses


def suffix_control():
    # Independently count prefix alternatives and suffix observations for a toy law.
    whole, prefix, suffix = Counter(), Counter(), Counter()
    for k, i, j, t in product(range(1, 3), range(3), range(3), range(3)):
        before = "1"*k + "0"*i + "1"*j + "0"*t
        runs = [bit for bit, _ in groupby(before)]
        if runs == ["1", "0"]:
            prefix[before, i > 0, k < before.count("1")] += 1
        for counts in product(range(3), repeat=3):
            out = before
            marks = []
            for bit, count in zip("101", counts):
                marks.append(bool(count and bit != out[-1]))
                out += bit * count
            if marks[0]:
                groups = ["".join(group) for _, group in groupby(out)]
                split = len(groups) - sum(marks)
                require("".join(groups[:split]) == before, "reverse mark ordinal")
                if split == 2:
                    whole[out, tuple(marks), i > 0, k < len(groups[0])] += 1
    for k, i, j in product(range(1, 3), range(3), range(3)):
        suffix["1"*k + "0"*i + "1"*j, (True, i > 0, i > 0 and j > 0)] += 1
    factored = Counter()
    for (before, e, f), mass in prefix.items():
        for (after, marks), count in suffix.items():
            factored[before + after, marks, e, f] += mass*count
    require(whole == factored and sum(whole.values()) > 0, "suffix factorization")


def controls(tables):
    suffix_control()
    published = (121723746703900, 3042070979003, 384752418263)
    require(F(sum(published), 10**15) > BASE, "published component floors")
    require(sum(WEIGHTS) == DEN and len(WEIGHTS) == len(LENGTHS), "run law")
    for h, s, ell in [(2, 3, 5), (7, 2, 2)]:
        for u, v in product(range(1, 6), repeat=2):
            c, a, b, joint = class_counts(h, s, ell, u, v)
            scale = factorial(u) * factorial(v)
            require(joint == 0 and c*scale == h**u * ell**v, "zero cell")
            require(a*scale == h**u * ((s+ell)**v - ell**v), "first mark")
            require(b*scale == ((h+s)**u - h**u - s**u)*ell**v, "guard spill")
            require(b*scale != ((h+s)**u - h**u)*ell**v, "vanished guard control")
    require(mutual_lower(31, 0, 9, tables) == 0, "constant event")
    for x in (1, 2, 9, 127, 1025, 80173):
        require(mutual_lower(x, x, 0, tables) <= 2*x*LOG_UNIT, "fair bit upper")
        require(mutual_lower(x, x, 0, tables) > F(19999,10000)*x*LOG_UNIT,
                "fair bit lower")
    require(mutual_lower(3, 5, 7, tables) <= mutual_lower(3, 5, 0, tables),
            "mass in the neither cell")


def binomial_ratio(rate, m, d):
    exp_lo, _ = exp_negative(RATE / m)
    require(d <= exp_lo, "binomial comparison domain")
    return rate * RATE / (m * (1-exp_lo))


def compare_enclosures(rate):
    for d, m, threshold in [(F(9,10), 2, F(13302194575, 10**12)),
                             (F(19,20), 4, F(6496826659, 10**12))]:
        point = (1-d) * binomial_ratio(rate, m, d)
        require(point > threshold, "pointwise capacity threshold")
        print(f"C({d}) >= {floor_at(point, 10**12)}/10^12")
    # Last two cells of the published enclosure. Endpoints below are thousandths.
    bins = [(900, 2), (909, 2), (938, 3), (953, 4), (962, 5), (968, 6),
            (973, 7), (976, 8), (979, 9), (981, 10), (1000, 0)]
    left = F(209,250)
    mean_upper = F(6521572012, 10**12)
    source_gain = F(0)
    for endpoint, m in bins:
        right = F(endpoint, 1000)
        old = F(12928926057, 10**11) if right <= F(9,10) else BASE
        new = binomial_ratio(rate, m, right) if m else rate
        require(left < right and new > old, "cell improvement")
        published_transfer = binomial_ratio(BASE, m, right) if m else BASE
        area = (right-left) * (2-left-right) / 4
        mean_upper -= (new-old) * area
        source_gain += (new-max(old, published_transfer)) * area
        left = right
    require(mean_upper < F(6492125777, 10**12), "mean radius threshold")
    require(source_gain > F(122398, 10**10), "improvement with the same transfer")
    print(f"gain over the same transfer >= {floor_at(source_gain, 10**12)}/10^12")
    print(f"mean radius <= {ceil_at(mean_upper, 10**12)}/10^12")


def certificate(min_rate=F(126898827318, 10**12)):
    rows = poisson_table()
    tables = log_tables()
    controls(tables)
    probabilities = [F(w, DEN) for w in WEIGHTS]
    mean = RATE * sum(n*q for n, q in zip(LENGTHS, probabilities))
    positive = 1 - sum(q * F(rows[n][0][1], UNIT) for n, q in zip(LENGTHS, probabilities))
    short = LENGTHS[0]
    by_length = [F(0), F(0)]
    for h, ph in zip(LENGTHS[1:], probabilities[1:]):
        for ell, pl in zip(LENGTHS, probabilities):
            longer = (ell == short)
            term = probabilities[0]**2 * ph * pl * block_credit(h, ell, rows, tables) / mean
            by_length[longer] += term * (positive if longer else 1)
    lower = BASE + sum(by_length)
    require(lower > min_rate, "normalized capacity threshold")
    require(lower < F(127, 1000), "reject an inflated certificate endpoint")
    for label, value in zip(("three-run blocks", "longer blocks", "normalized rate"),
                            [*by_length, lower]):
        print(f"{label} >= {floor_at(value, 10**12)}/10^12")
    compare_enclosures(lower)
    print("PASS: directed certificate and negative controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-rate", default="126898827318/1000000000000")
    args = parser.parse_args()
    certificate(min_rate=F(args.min_rate))
