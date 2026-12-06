"""Verify: no Maass newform of level N | 8610 and trivial character has eigenvalue below 1/4.

For each of the 32 levels N | 8610 and each of the 2^(omega(N)+1) Atkin-Lehner sign and
parity classes, the script builds a test function and checks rigorously (interval
arithmetic on integers, see ball.py) that the trace of the class over its newforms is
smaller than the least value of the test function on the exceptional spectrum.  Hence the
class has no newform with eigenvalue in (0, 1/4), and Selberg's eigenvalue conjecture
holds for Gamma_0(8610) and for Gamma_0(N), N | 8610.
"""
import sys
import time

import level_certificates
import positivity_certificate
from class_trace import TraceEngine

TOP_LEVEL = 8610
# number of hat functions used for each level (the support of g is [-size/2, size/2])
SIZES = {205: 16, 287: 20, 574: 24, 615: 20, 861: 20, 1230: 16, 1435: 28, 1722: 16, 2870: 24,
         4305: 28, 8610: 28}
DEFAULT_SIZE = 12


def main():
    start = time.time()
    engine = TraceEngine(level_certificates.DELTA, 2 * max(SIZES.values()) - 1)
    rows = level_certificates.certify_divisors(engine, TOP_LEVEL, SIZES, DEFAULT_SIZE)
    for level, classes, size, bound in rows:
        print("level %4d  classes %2d  support %4.1f  exceptional newforms per class <= %s"
              % (level, classes, float(2 * size * level_certificates.DELTA),
                 positivity_certificate.decimal_upper(bound, 4)))
    classes = sum(row[1] for row in rows)
    if len(rows) != 32 or classes != 486:
        raise RuntimeError("unexpected number of levels or classes")
    print("certified %d classes at %d levels in %.1f s" % (classes, len(rows), time.time() - start))
    print("PASS: no exceptional newform of level N | 8610; Selberg's conjecture holds for Gamma_0(8610)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
