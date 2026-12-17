"""Certify the orbit-averaged six-labelling on a 576-point lattice quotient."""

from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bessel_partial(n, x, stop):
    return sum(
        (-1) ** k * (x / 2) ** (2 * k + n) / (factorial(k) * factorial(k + n))
        for k in range(stop + 1)
    )


lo, hi = Q(552, 100), Q(553, 100)
# Beyond both cutoffs the alternating tails decrease at x <= 6.
require(bessel_partial(0, lo, 12) < 0 < bessel_partial(0, hi, 13), "second root")
for i in range(552, 601):
    require(bessel_partial(1, Q(i, 100), 12) < -Q(27, 100), "J1 grid bound")
require(Q(27, 100) - Q(1, 200) > Q(1, 4), "J1 Lipschitz margin")
require(hi**2 * Q(196, 169) < 36, "upper argument at active shells")
require(Q(199, 169) < Q(109, 100) ** 2, "length ratio bound")


def key(u, v):
    # Adjugate of the column matrix ((18, 12), (-12, 24)).
    return ((24 * u + 12 * v) % 576, (-12 * u + 18 * v) % 576)


points, index = [(0, 0)], {key(0, 0): 0}
for u, v in points:
    for s, t in ((1, 0), (0, 1)):
        w = (u + s, v + t)
        k = key(*w)
        if k not in index:
            index[k] = len(points)
            points.append(w)

colors = Path(__file__).with_name("parts-period-coloring.txt").read_text().strip()
require(len(points) == len(colors) == 576 and set(colors) == set("012345"), "quotient size")


def orient(u, v):
    orbit = set()
    for _ in range(6):
        orbit.update(((u, v), (v, u)))
        u, v = -v, u + v
    return orbit


orbits = {}
for u in range(-17, 18):
    for v in range(-17, 18):
        shell = u * u + u * v + v * v
        if 169 <= shell <= 199:
            O = orient(u, v)
            orbits[(shell, min(O))] = O

require(len(orbits) == 13, "direction orbit count")
active = Counter()
for (shell, rep), O in sorted(orbits.items()):
    bad = sum(
        colors[i] == colors[index[key(u + s, v + t)]]
        for s, t in O
        for i, (u, v) in enumerate(points)
    )
    require(bad % 2 == 0, "opposite directions have equal totals")
    active[shell] += bad // 2
    lower = (lo * Q(1, 4) * (shell - 169) / (169 * Q(209, 100))) ** 2
    require(not bad or shell <= 196, "nonzero shell outside derivative interval")
    require(Q(bad, len(points) * len(O)) <= lower, f"unbounded orbit {rep}")
    print(f"shell {shell}, orbit {rep}: {bad}/{len(points) * len(O)}")
require({k: v for k, v in active.items() if v} == {192: 12, 193: 20, 196: 18}, "active counts")
print("PASS: the rotated and translated torus labelling dominates every edge weight.")
