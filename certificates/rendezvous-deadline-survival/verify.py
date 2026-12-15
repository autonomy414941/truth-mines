"""Exact lower Riemann sum for the symmetric rendezvous bound."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import factorial

# Interior bin endpoints in units of t/48. Row j is used near t=(16+j)/8.
PARTITIONS = (
    (14, 30), (17, 31), (18, 32), (11, 22, 33), (13, 24, 34),
    (7, 17, 26, 35), (11, 20, 28, 36), (13, 21, 28, 36),
    (10, 18, 24, 30, 37), (6, 14, 20, 25, 30, 37),
    (7, 14, 19, 23, 27, 32, 38), (6, 13, 18, 22, 25, 28, 32, 38),
    (6, 12, 17, 20, 23, 26, 29, 33, 38),
    (7, 13, 17, 20, 22, 24, 26, 28, 31, 35, 41),
    (9, 14, 17, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 39),
)
SCALE = 10**9
GRID = 128
MEAN_CELLS = 24


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def down(x):
    return F((x * SCALE).__floor__(), SCALE)


@lru_cache(maxsize=None)
def exp_upper(x):
    require(0 <= x <= 2, "Taylor bound outside its certified range")
    total = term = F(1)
    for j in range(1, 17):
        term *= x / j
        total += term
    majorant = total + (term * x / 17) / (1 - x / 18)
    return -down(-majorant)


def clamp(x, lo, hi):
    return min(hi, max(lo, x))


def bin_floor(t, l, u):
    low_exp, high_exp = exp_upper(l / 2), exp_upper(u / 2)
    lower = F(1)
    for j in range(1, MEAN_CELLS + 1):
        weight = F(j, MEAN_CELLS)
        hi = l + (u-l) * weight
        lo = hi - (u-l) / MEAN_CELLS
        x = clamp(t/2, lo, hi)
        v = x * (1 - x/t)
        y = clamp((u+l)/2, lo, hi)
        variance = (u-y) * (y-l)
        g = (1-v)**2
        tangent = 1-5*v/4 if v <= F(1, 2) else (1+v)*g
        chord = (1-weight)*low_exp + weight*high_exp
        lower = min(lower, max(0, g-variance/2, tangent-variance) / chord**2)
    return down(lower)


def deadline_floor(t, cuts):
    endpoints = [F(0), *(t*i/48 for i in cuts), t]
    require(all(l < u for l, u in zip(endpoints, endpoints[1:])), "bin order")
    coefficients = [bin_floor(t, l, u) for l, u in zip(endpoints, endpoints[1:])]
    if min(coefficients) == 0:
        return F(0)
    return down(1 / sum(1/q for q in coefficients))


def prefix_integrand_lower(x):
    # Divide the degree-11 lower Taylor polynomial for exp(-x)-1+2x by x.
    q = F(1)
    term = F(1)
    for k in range(2, 12):
        term *= x/k
        q += term if k % 2 == 0 else -term
    require(q >= 1, "prefix denominator")
    return 1-x/q


def controls():
    # The untruncated difference of squares can spuriously count two long
    # mismatches. The tangent correction is needed below the contact point.
    h = F(6, 5)
    require((1-h)**2 > 0 and max(0, 1-h)**2 == 0, "positive-part control")
    x = F(1, 4)
    require((1+x)*(1-x)**2 - (1-5*x/4) == x*(x-F(1, 2))**2,
            "tangent identity")
    require((1+x)*(1-x)**2 > (1 + (1+2*x)*(1-2*x)**2)/2,
            "raw minorant violates convexity")
    require(exp_upper(F(0)) == 1 and exp_upper(F(1)) > F(27182818, 10**7),
            "exponential enclosure")
    # Extremal unequal bin masses attain the harmonic lower bound. An
    # arithmetic mean here would discard the same-bin probability factor.
    costs = [F(1), F(1, 4)]
    weights = [F(1, 5), F(4, 5)]
    collision_cost = sum(p*p*c for p, c in zip(weights, costs))
    require(collision_cost == 1 / sum(1/c for c in costs), "harmonic equality")
    require(collision_cost < sum(p*c for p, c in zip(weights, costs)),
            "same-bin probability is quadratic")
    # Enumerate masks on a four-slot interval, with a nonuniform private law.
    masks = [frozenset(), frozenset((0, 1)), frozenset((0, 2, 3))]
    law = [F(1, 6), F(1, 3), F(1, 2)]
    slot = F(2, 3)
    mean = sum(p*len(a)*slot for p, a in zip(law, masks))
    mean_h = mean_q2 = F(0)
    for p, a in zip(law, masks):
        for q, b in zip(law, masks):
            h = len(a ^ b)*slot/2
            diff = abs(len(a)-len(b))*slot/2
            mean_h += p*q*h
            mean_q2 += p*q*diff**2
            actual = max(0, 1-h-diff)*max(0, 1-h+diff)
            require(actual >= max(0, 1-h)**2-diff**2, "clipped product")
    occupancy = [sum(p for p, a in zip(law, masks) if z in a) for z in range(4)]
    require(mean_h == slot*sum(s*(1-s) for s in occupancy), "occupancy identity")
    require(2*mean_q2 == sum(p*(len(a)*slot-mean)**2 for p, a in zip(law, masks)),
            "mass variance identity")
    # Identical and distinct independent Bernoulli coordinates at two sizes.
    delta = F(1, 16)
    t = 4-delta
    p, q = F(1, 2)+delta/2, F(1, 2)-delta/2
    require(t*p*(1-q) > 1 and t*p*(1-p) < 1, "level separation")
    # Directly enumerate conditional permutations, including the home mismatch.
    n = 5
    sigmas = [s for s in permutations(range(n)) if s[0] != 0]
    board = {(1, 2), (1, 3), (2, 1), (3, 4), (4, 0)}
    survivors = [s for s in sigmas if all(s[i] != j for i,j in board)]
    masses = sorted((F(sum(s[i] == j for s in survivors), len(sigmas))
                     for i in range(n) for j in range(n)), reverse=True)
    require(len(sigmas) == factorial(n)-factorial(n-1), "initial conditioning")
    p0 = F(len(survivors), len(sigmas))
    for k in range(n+1):
        future = [(0, j) for j in range(k)]
        actual = F(sum(all(s[i] != j for i,j in future) for s in survivors),
                   len(sigmas))
        require(actual >= max(0, p0-sum(masses[:k])), "cofactor union bound")
    require(p0 > 0 and max(masses) > p0 / n, "nonuniform cofactor control")


def main(min_total=F(733664, 10**6)):
    controls()
    a = F(63, 32)
    start, stop = int(a * GRID), 15 * GRID // 4
    tail = F(0)
    for j in range(start+1, stop+1):
        t = F(j, GRID)
        row = (8*t + F(1, 2)).__floor__()-16
        tail += deadline_floor(t, PARTITIONS[row]) / GRID
    cells = 2048
    midpoints = (F(2*j+1, 2*cells) for j in range(cells))
    prefix = sum(down(prefix_integrand_lower(x)) for x in midpoints)/cells
    prefix -= F(11, 144*cells**2)
    charge = (2-a)**2/2
    increment = tail-charge
    bound = prefix + F(11254877, 10**8) + increment
    print("I0 >=", down(prefix), "tail >=", down(tail), "loss <=", charge)
    print("increment >=", down(increment), "total >=", down(bound))
    require(increment > F(18332, 10**6), "insufficient independent tail")
    require(bound > min_total, "expected-time threshold")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-total", default="733664/1000000")
    args = parser.parse_args()
    main(min_total=F(args.min_total))
