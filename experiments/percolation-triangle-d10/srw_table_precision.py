"""Measure what double precision costs in the SRW tables of the notebooks.

    python3 srw_table_precision.py notebooks DIM

SRW.nb fills, for each node v, the table I[n, l](v) of SRW integrals of walks with at least l steps by
I[n, l+1] = I[n, l] - I[n-1, l], from I[n, 0] = SRWIntegral[v, n, d] (SRWIntegralsData.nb, 30 digits) and
I[0, l] = SRWTo[v, l, d] / (2d)^l (SRWCountData.nb, exact).  The notebook does the differences with 30 digits;
build_mathics_sources.py rounds the data to double precision, so the runs here do them in doubles.  This script
does both, the reference with the data taken as exact and 80 digits, and prints the largest absolute and
relative difference for each l, over all nodes and n = 1..4.
"""
import re
import sys
from pathlib import Path

import mpmath

mpmath.mp.dps = 80
NUMBER = r"([0-9.]+)(?:`[0-9.]*)?(?:\*\^(-?\d+))?"


def read(path):
    return Path(path).read_text(encoding="utf-8").replace("\\\r\n", "").replace("\\\n", "")


def main():
    folder, d = Path(sys.argv[1]), int(sys.argv[2])
    counts = {(v, int(l)): int(val) for v, l, val in re.findall(
        r"SRWTo\[\{([0-9, ]*)\}, (\d+), %d\] = \s*(\d+)" % d, read(folder / "SRWCountData.nb"))}
    integrals = {}
    for v, n, mantissa, exponent in re.findall(
            r"SRWIntegral\[\{([0-9, ]*)\}, (\d+), %d\] = \s*%s" % (d, NUMBER), read(folder / "SRWIntegralsData.nb")):
        integrals[(v, int(n))] = mpmath.mpf(mantissa) * mpmath.mpf(10) ** int(exponent or 0)
    nodes = sorted({v for v, _ in integrals})
    worst = {}
    for v in nodes:
        exact = {(0, l): mpmath.mpf(counts[(v, l)]) / mpmath.mpf(2 * d) ** l for l in range(21)}
        double = {key: float(value) for key, value in exact.items()}
        for n in range(1, 5):
            exact[(n, 0)] = integrals[(v, n)]
            double[(n, 0)] = float(integrals[(v, n)])
        for l in range(20):
            for n in range(1, 5):
                exact[(n, l + 1)] = exact[(n, l)] - exact[(n - 1, l)]
                double[(n, l + 1)] = double[(n, l)] - double[(n - 1, l)]
        for (n, l), value in exact.items():
            if n == 0:
                continue
            error = abs(mpmath.mpf(double[(n, l)]) - value)
            a, r = worst.get(l, (0, 0))
            worst[l] = (max(a, error), max(r, error / abs(value)))
    print(f"d={d} nodes={len(nodes)} n=1..4")
    for l in sorted(worst):
        a, r = worst[l]
        print(f"l={l:2d} max abs error {mpmath.nstr(a, 3)}  max rel error {mpmath.nstr(r, 3)}")


if __name__ == "__main__":
    main()
