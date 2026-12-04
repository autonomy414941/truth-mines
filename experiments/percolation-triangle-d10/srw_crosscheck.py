"""Compare tabulated SRW integrals I_{n,0}(x) = (1/(n-1)!) int_0^inf t^(n-1) e^(-t) prod_i I_{x_i}(t/d) dt with an Arb
quadrature over [0, 10^7] plus the leading tail term.  A consistency check of the data, not an enclosure.

Usage: python3 srw_crosscheck.py build/data/SRWIntegralsData.nb D
"""
import re
import sys

from flint import acb, arb, ctx

ctx.prec = 64
data = open(sys.argv[1]).read().replace("\r\n", "\n")
d = int(sys.argv[2])


def node_vector(node):
    # node {a1, a2, ...}: a_k coordinates equal k, the others are 0
    x = []
    for k, count in enumerate(node, start=1):
        x += [k] * count
    return x


def I(n, x, top=7):
    """Arb value of I_{n,0}(x) over [0, 10^top] plus the asymptotic tail (sanity check, not an enclosure)."""
    def f(t, analytic):
        s = t / d
        out = t ** (n - 1) if n > 1 else acb(1)
        out *= s.bessel_i(0, scaled=True) ** (d - len(x))
        for xi in x:
            out *= s.bessel_i(xi, scaled=True)
        return out

    edges = [0, 1] + [10 ** j for j in range(1, top + 1)]
    total = acb(0)
    for lo, hi in zip(edges, edges[1:]):
        total += acb.integral(f, lo, hi, rel_tol=arb(2) ** -34)
    T = arb(10) ** top
    tail = T ** (n - arb(d) / 2) * (arb(d) / (2 * arb.pi())) ** (arb(d) / 2) / (arb(d) / 2 - n)
    fact = 1
    for k in range(1, n):
        fact *= k
    return (total.real + tail) / fact


pat = re.compile(r"SRWIntegral\[\{([0-9, ]*)\}, (\d+), " + str(d) + r"\] = \s*([0-9.]+)(?:`[0-9.]*)?(?:\*\^([-+]?\d+))?")
rows = []
for m in pat.finditer(data):
    node = [int(a) for a in m.group(1).split(",")]
    n = int(m.group(2))
    value = float(m.group(3)) * (10.0 ** int(m.group(4)) if m.group(4) else 1.0)
    rows.append((node, n, value))
want = [([0], 1), ([1], 1), ([0, 1], 1), ([0], 3), ([1], 3), ([0], 4), ([1], 4)]
for node, n, value in rows:
    if (node, n) in want:
        ours = I(n, node_vector(node))
        print(f"d={d} n={n} node={node} table={value:.12g} arb={float(ours.mid()):.12g} reldiff={abs(float(ours.mid()) - value) / value:.2e}")
