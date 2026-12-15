"""om_cells.py N R FILE [--cells] [--expect-complete-cells K]

Reads a chirotope of a uniform oriented matroid of rank R on N elements (the last line of FILE
that consists of + and - only: one sign for each R-subset, subsets in increasing order of their
bit masks) and checks it without using the program that produced it:
  - the three-term Grassmann-Pluecker relations hold,
  - the number of topes is 2 * sum_{i<R} C(N-1, i),
  - the topes found through the circuits (no circuit conforms) are the topes found through the
    cocircuits (the sign vectors around the vertices).
The exit status is 0 exactly when all three hold (and, if --expect-complete-cells K is supplied,
the number of complete cells equals K).
Then it prints the number of cells (topes up to sign) by number of facets, and with --cells the
cells bounded by all N elements together with their Hamming distances.
"""
import argparse
import itertools
import math
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("path")
    parser.add_argument("--cells", action="store_true")
    parser.add_argument("--expect-complete-cells", type=int, default=None)
    args = parser.parse_args()
    n, r, path = args.n, args.r, args.path

    with open(path, encoding="utf-8") as stream:
        lines = [line.strip() for line in stream if line.strip() and set(line.strip()) <= {"+", "-"}]
    if not lines:
        print("no sign line found in chirotope file")
        return 2
    signs = lines[-1]
    bases = sorted(sum(1 << e for e in c) for c in itertools.combinations(range(n), r))
    if len(signs) != len(bases):
        print("expected %d signs, found %d" % (len(bases), len(signs)))
        return 2
    chi = {b: (1 if s == "+" else -1) for b, s in zip(bases, signs)}

    bad = 0
    for a in itertools.combinations(range(n), r - 2):
        am = sum(1 << e for e in a)
        rest = [e for e in range(n) if e not in a]
        for p, q, s, t in itertools.combinations(rest, 4):
            def x(i, j):
                return chi[am | 1 << i | 1 << j]
            terms = {x(p, q) * x(s, t), -x(p, s) * x(q, t), x(p, t) * x(q, s)}
            bad += len(terms) == 1
    full = (1 << n) - 1
    tope = bytearray([1]) * (1 << n)
    for s in itertools.combinations(range(n), r + 1):
        sm = sum(1 << e for e in s)
        pat = 0
        for i, e in enumerate(s):
            if chi[sm ^ (1 << e)] * (-1) ** i > 0:
                pat |= 1 << e
        rest = full ^ sm
        q = rest
        while True:
            tope[pat | q] = 0
            tope[(sm ^ pat) | q] = 0
            if q == 0:
                break
            q = (q - 1) & rest
    # The same set from the cocircuits. The r-1 elements of Z meet in a vertex; the cocircuit has
    # the sign (-1)^(number of z in Z above e) chi(Z + e) at e, and the 2^(r-1) cells around the
    # vertex are the sign vectors that agree with it outside Z.
    around = bytearray(1 << n)
    for z in itertools.combinations(range(n), r - 1):
        zm = sum(1 << e for e in z)
        y = 0
        for e in range(n):
            if not zm >> e & 1 and chi[zm | 1 << e] * (-1) ** sum(1 for t in z if t > e) > 0:
                y |= 1 << e
        q = zm
        while True:
            around[y | q] = 1
            around[(full ^ zm ^ y) | q] = 1
            if q == 0:
                break
            q = (q - 1) & zm
    differ = sum(1 for x in range(1 << n) if around[x] != tope[x])
    count = sum(tope)
    expect = 2 * sum(math.comb(n - 1, i) for i in range(r))
    hist = [0] * (n + 1)
    complete = []
    for x in range(1 << n):
        if tope[x]:
            d = sum(tope[x ^ (1 << e)] for e in range(n))
            hist[d] += 1
            if d == n and x & 1:
                complete.append(x)
    complete_count = hist[n] // 2
    print("Grassmann-Pluecker violations %d, topes %d (expected %d)" % (bad, count, expect))
    print("sign vectors on which the circuits and the cocircuits disagree: %d" % differ)
    print("cells by number of facets:", " ".join(str(h // 2) for h in hist))
    print("complete cells:", complete_count)
    if args.cells:
        for x in complete:
            print("  ", "".join("+" if x >> e & 1 else "-" for e in range(n)))
        for x, y in itertools.combinations(complete, 2):
            d = bin(x ^ y).count("1")
            print("   distance", min(d, n - d))
    if bad != 0 or count != expect or differ != 0:
        return 1
    if args.expect_complete_cells is not None and complete_count != args.expect_complete_cells:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
