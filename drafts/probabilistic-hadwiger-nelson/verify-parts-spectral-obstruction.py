"""Check a shell-wise certificate for Parts's (30,169,199) e-graph."""

from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def j0_partial(x, stop):
    return sum((-x * x / 4) ** k / factorial(k) ** 2 for k in range(stop + 1))


lo, hi, xmax = Q(12, 5), Q(241, 100), Q(131, 50)
# After the initial term, the terms are decreasing at these arguments.
require(j0_partial(lo, 5) > 0 > j0_partial(hi, 6), "J0 root bracket")
require(hi**2 * Q(199, 169) < xmax**2, "J1 interval contains all arguments")
require(Q(199, 169) < Q(109, 100) ** 2, "length denominator bound")

# The degree-seven alternating lower bound on J1 is decreasing here.
derivative_upper = Q(1, 2) - 3 * lo**2 / 16 + 5 * xmax**4 / 384 - 7 * lo**6 / 18432
j1_at_xmax = xmax / 2 - xmax**3 / 16 + xmax**5 / 384 - xmax**7 / 18432
require(derivative_upper < 0 and j1_at_xmax > Q(23, 50), "J1 lower bound")

m, a, b = 30, 169, 199
vertices = [
    (u, v)
    for u in range(-m, m + 1)
    for v in range(-m, m + 1)
    if abs(u + v) <= m
]
colors = Path(__file__).with_name("parts-169-199-coloring.txt").read_text().strip()
require(len(vertices) == len(colors) == 2791 and set(colors) == set("012345"), "vertex count")
edges, mono = Counter(), Counter()
for j, (u, v) in enumerate(vertices):
    for i in range(j):
        dx, dy = u - vertices[i][0], v - vertices[i][1]
        shell = dx * dx + dx * dy + dy * dy
        if a <= shell <= b:
            edges[shell] += 1
            mono[shell] += colors[i] == colors[j]

require(sum(edges.values()) == 132558 and sum(mono.values()) == 122, "total counts")
require(edges[a] == 17586 and mono[a] == 0, "unit shell")
for shell, count in sorted(edges.items()):
    lower = count * (lo * Q(23, 50) * (shell - a) / (a * Q(209, 100))) ** 2
    require(lower >= mono[shell], f"shell {shell} does not pass")
    print(f"shell {shell}: {count} edges, {mono[shell]} monochromatic, lower >= {float(lower):.6f}")
print("PASS: no nonnegative shell-constant weighting passes this radial spectral test.")
