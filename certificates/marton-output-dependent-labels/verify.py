"""Enclose the Marton gap from the published dual bound and sparse seed."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path


def require(test, explanation):
    if not test:
        raise ArithmeticError(explanation)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = point(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, scalar):
        endpoints = (scalar * self.lo, scalar * self.hi)
        return Interval(min(endpoints), max(endpoints))

    __rmul__ = __mul__


def point(x):
    return Interval(Q(x), Q(x))


@lru_cache(maxsize=None)
def log_interval(x):
    """Monotonicity and correctly rounded Decimal.ln, widened by one ulp."""
    require(x > 0, "log domain")
    with localcontext() as ctx:
        ctx.prec = 55
        ctx.rounding = ROUND_FLOOR
        low = Decimal(x.numerator) / Decimal(x.denominator)
        ctx.rounding = ROUND_CEILING
        high = Decimal(x.numerator) / Decimal(x.denominator)
        return Interval(Q(low.ln().next_minus()), Q(high.ln().next_plus()))


D = 10**12
Y = ((385361043864, 358548005177, 256090950959),
     (790302113033, 91025394735, 118672492232),
     (113168779849, 520687239901, 366143980250))
Z = ((390396602690, 207292393713, 402311003597),
     (293627666338, 40944965497, 665427368165),
     (396880111705, 507497881167, 95622007128))
P = tuple(Q(n, D) for n in (704504835923, 172563088231, 122932075846))
ALPHA = Q(".546388044486")
DUAL_COST = (0, Q("-.393210549796"), Q("-.149290191142"))
# HLL's global one-letter dual upper certificate, pinned in the manuscript.
B = Q(-208853476610994925624511174414902728354161532356683476920205095012619157959321963013876574107,
      196159429230833773869868419475239575503198607639501078528000000000000000000000000000000000000)
AY = (Q(".006663085856"), 1, 1)
BZ = (1, 0, Q(".917979256310"))


def entropy(probs):
    return sum((-log_interval(p) * p for p in probs if p), point(0))


def old_output(channel):
    return [sum(p * Q(row[j], D) for p, row in zip(P, channel))
            for j in range(3)]


def project(table, axes):
    result = defaultdict(int)
    for key, weight in table.items():
        result[tuple(key[i] for i in axes)] += weight
    return result


def H(table, axes):
    counts = project(table, axes)
    total = sum(counts.values())
    return entropy(Q(x, total) for x in counts.values())


def component_branches(rows):
    # Y and Z need separate marginals only. The last coordinate of a table
    # key is a pair of old output letters encoded as a single integer.
    uvw = defaultdict(int)
    tables = [defaultdict(int), defaultdict(int)]
    for w, u, v, x1, x2, weight in rows:
        uvw[w, u, v] += weight
        for table, channel in zip(tables, [Y, Z]):
            for a, n in enumerate(channel[x1]):
                for b, m in enumerate(channel[x2]):
                    table[w, u, v, 3*a + b] += weight*n*m
    require(sum(uvw.values()) == D, "seed mass")
    for pos in (3, 4):
        require(all(sum(r[-1] for r in rows if r[pos] == i) == P[i]*D
                    for i in range(3)), "seed input marginal")
    require(all(sum(t.values()) == D**3 for t in tables), "channel mass")

    def conditional_private(table, variable):
        return (H(uvw, (0, variable)) + H(table, (0, 3))
                - H(uvw, (0,)) - H(table, (0, variable, 3)))

    j = (conditional_private(tables[0], 1) + conditional_private(tables[1], 2)
         - H(uvw, (0, 1)) - H(uvw, (0, 2)) + H(uvw, (0,)) + H(uvw, (0, 1, 2)))
    return [j + H(uvw, (0,)) + H(t, (3,)) - H(t, (0, 3)) for t in tables]


def support_size(flags, size):
    return sum((size if a > 0 else 0) + (1 if a < 1 else 0) for a in flags)


def dot(row, coeff):
    return sum((Q(n, D) * c for n, c in zip(row, coeff)), point(0))


def oscillation_upper(components):
    return max(v.hi for v in components) - min(v.lo for v in components)


def check_private_region_controls():
    # A perfect Y-channel with a constant Z-output. Let W=X and transmit
    # J=X over an always delivered binary Z-label. The same old auxiliary
    # misses the rate point (log 2, 0) that the projected region supplies.
    fair = entropy([Q(1, 2), Q(1, 2)])
    zero = H({(0,): 2}, (0,))
    require(zero.lo <= 0 <= zero.hi < Q("1e-45"), "constant old Z-output")
    require(fair.lo > Q(".69"), "common bit visible after labeling")
    # A singleton label has zero payload. With constant base outputs a fair
    # independent delivery coin conveys zero bits, but a flag equal to the
    # private bit violates conditional independence and conveys the full bit.
    independent_flag = {(u, delivered): 1 for u in range(2) for delivered in range(2)}
    input_flag = {(0, 0): 1, (1, 1): 1}
    def flag_information(table):
        return H(table, (0,)) + H(table, (1,)) - H(table, (0, 1))
    require(flag_information(independent_flag).hi < Q("1e-45"),
            "independent singleton delivery")
    require(flag_information(input_flag).lo > Q(".69"),
            "input-dependent delivery counterexample")
    # Test the support argument on integer caps, including C negative and
    # a redundant individual cap. All vertices of these polygons are integral.
    cases = 0
    for a in range(4):
        for b in range(4):
            for c in range(-1, a+b+1):
                for h in range(4):
                    for j in range(h+1):
                        single_user = h*a
                        old_support = max((h*x+j*y for x in range(a+1)
                                           for y in range(b+1) if x+y <= c),
                                          default=0)
                        old_support = max(old_support, single_user)
                        for dy, dz in ((0, 2), (1, 0), (2, 1)):
                            target = max((h*x+j*y for x in range(a+dy+1)
                                          for y in range(b+dz+1)
                                          if x+y <= c+dy+dz), default=0)
                            require(target <= old_support+h*dy+j*dz,
                                    "support bound for the full region")
                            cases += 1
    return cases


def verify(seed_path=None):
    require(all(sum(row) == D and min(row) > 0 for row in Y+Z), "channels")
    require(sum(P) == 1, "input distribution")
    require(log_interval(Q(1)).lo <= 0 <= log_interval(Q(1)).hi, "log(1)")
    seed_file = Path(seed_path) if seed_path is not None else Path(__file__).with_name("seed.txt")
    with seed_file.open() as stream:
        header = next(stream).split()
        require(header == "q w u v x1 x2 numerator".split(), "seed fields")
        rows = [tuple(map(int, line.split())) for line in stream]
    require(len(rows) == len(set(r[:-1] for r in rows)) == 51, "sparse seed keys")
    require(all(0 <= r[0] < 2 and 0 <= r[1] < 2 and
                all(0 <= i < 4 for i in r[2:4]) and
                all(0 <= i < 3 for i in r[4:6]) and r[-1] > 0 for r in rows),
            "seed values")
    a, b = [component_branches([r[1:] for r in rows if r[0] == j])
            for j in (0, 1)]
    printed = ((183313856336, 183296001454), (183300820250, 183308095727))
    for branches, floors in zip((a, b), printed):
        for interval, low in zip(branches, floors):
            require(Q(low, D) <= interval.lo <= interval.hi < Q(low + 1, D),
                    "component branch in published interval")
    mu = Q(".28950946")
    lower = min((mu * u + (1-mu) * v).lo for u, v in zip(a, b))
    p_y, p_z = old_output(Y), old_output(Z)
    f = (ALPHA*entropy(p_y) + (1-ALPHA)*entropy(p_z) + B
         - sum(p*t for p, t in zip(P, DUAL_COST)))
    dy = [-log_interval(p) - 1 for p in p_y]
    dz = [-log_interval(p) - 1 for p in p_z]
    gradient = [ALPHA*dot(y, dy) + (1-ALPHA)*dot(z, dz) - t
                for y, z, t in zip(Y, Z, DUAL_COST)]
    def reward_bounds(row_y, row_z):
        sy = sum(Q(n, D)*a for n, a in zip(row_y, AY))
        sz = sum(Q(n, D)*b for n, b in zip(row_z, BZ))
        return sy*log_interval(Q(5)) + sz*log_interval(Q(14))

    reward = [reward_bounds(y, z) for y, z in zip(Y, Z)]
    residual = oscillation_upper([g+r for g, r in zip(gradient, reward)])
    expected = sum(p*r for p, r in zip(P, reward))
    one = f.hi + expected.hi + residual
    two = lower + 2*expected.lo
    require(f.hi < Q(".09165088339136") and lower > Q(".18330459432"),
            "one-letter dual and two-letter witness")
    require(residual < Q("1e-11") and two-2*one > Q("2.82e-6"),
            "strict unconditional separation")
    require((3*5*14, support_size(AY, 5), support_size(BZ, 14)) == (210, 16, 30),
            "positive-probability input/output sizes")
    # Without output dependence both rewards are constant in x.
    require(gradient[2].lo - gradient[0].hi > Q(".29"), "constant gates control")
    # A support line with the wrong sign cannot expose this seed.
    require((gradient[2]-reward[2]).lo - (gradient[0]-reward[0]).hi > Q(".58"),
            "reversed reward control")
    print("seed lower > .18330459432; dual upper < .09165088339136")
    print("tangent spread < 1e-11; alphabet sizes 210, 16, 30")
    print(f"one-letter upper ~ {float(one):.12f}; two-letter lower ~ {float(two):.12f}")
    print(f"private-region caps: {check_private_region_controls()} checks")
    print("two-letter surplus > 0.00000282 nats; negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", default=None)
    args = parser.parse_args()
    verify(seed_path=args.seed)
