"""Certify every level of a family of squarefree levels and write a table.

For a squarefree N let  kappa(N) = prod over the odd primes p | N of (p - 1) / 2.  The levels
with kappa(N) <= K form a finite set that contains every divisor of each of its members.
For each level the script tries the sizes of SIZES in turn and records the first size for
which every sign and parity class of the level gets a certificate (no exceptional newform).

    python3 -E -B run_family_certificates.py K OUTPUT.tsv [PART OF]

Rows:  level, kappa, classes, size, largest bound.  Levels already present in OUTPUT.tsv are
skipped, so an interrupted run can be continued.  The levels are treated by increasing
kappa, so the rows written so far always cover a family of the same kind.  With PART and OF
only the levels whose position in this order is PART modulo OF are treated.  A level without
a certificate is recorded with size 0 and is not tried again for the same OUTPUT.tsv; the
exit code is then 1.
"""
import os
import sys
import time
from fractions import Fraction

import level_certificates
import positivity_certificate
from class_trace import TraceEngine

SIZES = (12, 16, 20, 24, 28, 32, 36)
CACHE_LIMIT = 300000


def is_prime(n):
    if n < 2:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            return False
        p += 1
    return True


def kappa(level):
    """prod over the odd primes p | level of (p - 1) / 2."""
    value = Fraction(1)
    for p in level_certificates.prime_factors(level):
        if p > 2:
            value *= Fraction(p - 1, 2)
    return value


def family(bound):
    """Increasing list of the squarefree N with kappa(N) <= bound."""
    primes = [p for p in range(3, 2 * int(bound) + 2) if is_prime(p)]
    odd = []

    def extend(level, value, start):
        odd.append(level)
        for i in range(start, len(primes)):
            p = primes[i]
            new_value = value * Fraction(p - 1, 2)
            if new_value <= bound:
                extend(level * p, new_value, i + 1)

    extend(1, Fraction(1), 0)
    return sorted(odd + [2 * n for n in odd])


def certify_first_size(engines, level):
    """(size, classes, bound) for the first size of SIZES that certifies the level, else (0, classes, None)."""
    classes = 2 ** (len(level_certificates.prime_factors(level)) + 1)
    for size in SIZES:
        engine = engines[size]
        results = level_certificates.certify_level(engine, level, size)
        engine.release_atoms()
        bound, ok = level_certificates.worst_bound(results)
        if ok:
            return size, classes, bound
    return 0, classes, None


def main(argv):
    if len(argv) not in (3, 5):
        print(__doc__)
        return 2
    bound = Fraction(argv[1])
    path = argv[2]
    part, of = (int(argv[3]), int(argv[4])) if len(argv) == 5 else (0, 1)
    done = {}
    if os.path.exists(path):
        with open(path) as handle:
            for line in handle:
                cells = line.split("\t")
                if cells and cells[0].isdigit():
                    done[int(cells[0])] = int(cells[3])
    shared = {}
    engines = {size: TraceEngine(level_certificates.DELTA, 2 * size - 1, shared) for size in SIZES}
    ordered = sorted(family(bound), key=lambda n: (kappa(n), n))
    levels = [n for i, n in enumerate(ordered) if i % of == part]
    failed = [n for n in levels if done.get(n) == 0]
    with open(path, "a") as handle:
        if not done:
            handle.write("level\tkappa\tclasses\tsize\tbound\n")
        for level in levels:
            if level in done:
                continue
            start = time.time()
            size, classes, value = certify_first_size(engines, level)
            text = positivity_certificate.decimal_upper(value, 4) if value is not None else "none"
            handle.write("%d\t%s\t%d\t%d\t%s\n" % (level, kappa(level), classes, size, text))
            handle.flush()
            print("level %d: size %d bound %s (%.0f s)" % (level, size, text, time.time() - start), flush=True)
            if size == 0:
                failed.append(level)
            if len(shared) > CACHE_LIMIT:
                shared.clear()
    if failed:
        print("no certificate for the levels: %s" % " ".join(str(n) for n in sorted(failed)))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
