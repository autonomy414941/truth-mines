"""Exact numerical certificate for the two-scale linear Hadwiger bound."""

from dataclasses import dataclass, replace
from fractions import Fraction as F


class FailedCheck(Exception):
    pass


@dataclass(frozen=True)
class Parameters:
    short: F = F("15666.7425")
    long: F = F("45024.9873")
    gain: F = F("0.3667")
    separation: F = F("60769.7298")
    discount: F = F(1)
    log_cutoff: int = 4_000_000
    conclusion: int = 493_000


def discount(x):
    return sum(max(0, 2 * F(4, 5) ** j * x - 1) for j in range(4))


def vertices(child):
    """All breakpoints of the parent, child, and capped cost on [0,1]."""
    points = {F(0), F(1)}
    for j in range(4):
        kink = 1 / (2 * F(4, 5) ** j)
        for x in (kink, kink / child):
            if 0 <= x <= 1:
                points.add(x)
    return sorted(points)


def verify(p):
    checks = 0

    def require(condition, name):
        nonlocal checks
        if not condition:
            raise FailedCheck(name)
        checks += 1

    threshold = 1161
    base = F("4.01")
    main_step = 42 + F("517.5") + 12 * base + F("0.0001")
    first = 2 * base + main_step
    third = 4 * first + 3 * main_step
    require((F("0.7345") - 2 * p.gain) * threshold >= 1, "side exponent")
    require(p.gain * threshold >= 5 and 0 <= first <= 10_000, "bootstrap domain")
    require(p.short >= 2 * third + F("939.5") + 10 * first + F("0.0001"),
            "short coloring coefficient")
    require(F("144.4") + 4 * threshold <= p.short, "small log-log coloring")
    require(2 * 10**5 * 456 * 10**16 < 2**80, "piece prefactor")
    require((F("1.2235") + p.gain - F("1.5")) * threshold >= 80,
            "absorb the piece prefactor")
    require(p.long >= F("45024.9873"), "corollary for the accumulated core")

    short, long, cost = p.short, p.long, p.separation
    theta = 30 + long
    psi = 36_032 + short + long
    require(psi - theta - F("1.0001") > 36_000 + short, "maximal family")
    require(psi - theta - 24 - short >= F("3.0625") * 12, "first extraction")
    require(psi - 6 - long >= F("3.0625") * 12, "second extraction")
    require(cost >= theta + 24 + short + 24, "separate the first subgraph")
    require(cost >= theta + 12, "separate after intersection deletion")

    slope = F("897.5") + 10 * cost
    for child, times in [(F(4, 5), 1), (F(3, 5), 2)]:
        for x in vertices(child):
            saving = p.discount * (discount(x) - discount(child * x))
            require(saving <= times * max(0, 2 * x - 1), "capped separation")
            require(p.discount * discount(x) <= 2 * x, "potential lower bound")
    require(p.discount >= 0, "rounding the discount")
    available = slope - 2 * cost
    require(available >= F("137.5") + 17 + 2 * (psi + cost) + 2,
            "two successive separations")
    require(available - F("137.5") - 17 - 4 * cost >= 65, "child extraction")
    require(65 >= F("3.0625") * 21, "connectivity threshold")

    # After using eta*(a-4) >= 5, lower bounds for Lambda*(a-a')
    # are (a+1)*(179.5+2S) or (2a+6)*(179.5+2S).
    for times, constant in [(1, 1), (2, 6)]:
        unit = slope / 5
        require(times * unit >= F("179.5") + 2 * times * cost, "recursive slope")
        require(constant * unit >= 17, "recursive rounding allowance")
    # Every floor here is affine on an integer residue class modulo five.
    # Adding five to a raises the lower and upper child ranks by three
    # and four, and raises the number of roots assigned to each outer pair by two.
    for a in range(10, 15):
        lower_child = (3 * a + 4) // 5
        upper_child = (4 * a + 4) // 5
        outer_pair = 2 * a // 5
        require(5 * (a - lower_child) >= 2 * a - 4, "two separations at an integer rank")
        require(5 * (a - upper_child) >= a - 4, "one separation at an integer rank")
        require(a - outer_pair == lower_child and 2 * outer_pair <= upper_child,
                "root assignments")
        require(10 * min(lower_child, upper_child) >= 6 * a, "linkage capacity")

    cutoff = p.log_cutoff
    require(cutoff >= 4 and cutoff >= 2 * 1_600_000, "separation domain")
    require(cutoff <= 2000**2, "small-rank degree bound")
    require(F(cutoff**2, 6) - 4 >= 5 * slope, "eta allowance")
    require(4 * 960**2 * (1 + F(3, cutoff)) <= cutoff, "degree allowance")
    require(F(cutoff**3, 6) >= 10_000, "root size")
    root = 44 + slope - p.discount * cost * discount(F(1))
    require(root <= F(p.conclusion * 9999, 10000), "integer Hadwiger bound")
    require(180_001 <= p.conclusion, "small Hadwiger bound")
    return checks, root


def main():
    p = Parameters()
    checks, coefficient = verify(p)
    mutations = [
        (replace(p, short=p.short - F("0.0001")), "short coloring coefficient"),
        (replace(p, long=p.long - 1), "corollary for the accumulated core"),
        (replace(p, gain=F("0.36725")), "side exponent"),
        (replace(p, separation=p.separation - 1), "separate the first subgraph"),
        (replace(p, discount=F("1.0001")), "capped separation"),
        (replace(p, log_cutoff=3_000_000), "separation domain"),
        (replace(p, log_cutoff=3_300_000), "degree allowance"),
        (replace(p, conclusion=492_900), "integer Hadwiger bound"),
    ]
    for change, expected in mutations:
        try:
            verify(change)
        except FailedCheck as error:
            if str(error) != expected:
                raise
        else:
            raise FailedCheck(f"accepted mutation of {expected}")
    print(f"{checks} exact checks passed and {len(mutations)} invalid certificates were rejected.")
    print(f"The large-rank coefficient on h+1 is {coefficient}. The universal factor is {p.conclusion}.")


if __name__ == "__main__":
    main()
