"""Check the table of certificates family_certificates.tsv and replay a part of it.

The table was produced by run_family_certificates.py.  This script checks that

1. its levels are exactly the squarefree N with kappa(N) <= KAPPA_BOUND other than the
   levels of OPEN_LEVELS, where kappa(N) = prod over the odd primes p | N of (p - 1) / 2;
2. every row records a certificate (a size of the schedule and a bound 0.dddd) and the
   right kappa and class count;
3. the summary counts recorded in README.md hold: the number of levels in the table,
   the number of levels all of whose divisors are in the table, how many of these
   exceed 880, the largest one, and the numbers of classes;
4. REPLAY_LEVELS equals the exact set of table rows with level > 880 and size <= 16,
   and every such row reproduces exactly when computed again here;
5. the recomputation counts recorded in README.md hold.  A row certifies the newforms
   of its level only, and Gamma_0(N) needs the rows of all divisors of N.  The script
   counts the levels recomputed by the standard verification scripts (here, with a
   comparison of size and bound, or by verify_gamma0_2310.py and verify_gamma0_8610.py,
   which certify every divisor level without comparing the bound with the table), the
   groups above 880 for which this covers every divisor, and those for which it covers
   every divisor above 880 (divisors up to 880 fall in the range of earlier literature
   verifications cited in README.md).

REPLAY_LEVELS is fixed in this script, so the choice of the replayed rows does not depend
on the table.  These are the levels above 880 whose certificate needs at most 16 hat
functions.  The other rows are not recomputed here: they rest on the recorded run of
run_family_certificates.py, which reproduces them.

A recorded bound depends on the test function, which is chosen in floating point.  The
comparison of step 4 therefore also requires that this choice is reproduced exactly.  A
difference in the last digit of a bound would fail the comparison without invalidating
the certificate.
"""
import argparse
import pathlib
import re
import sys
from fractions import Fraction

import level_certificates
import positivity_certificate
import run_family_certificates
from class_trace import TraceEngine

TABLE = "family_certificates.tsv"
KAPPA_BOUND = 120
OPEN_LEVELS = (1599,)
REPLAY_LEVELS = (890, 894, 930, 938, 942, 966, 1002, 1070, 1110, 1155, 1190, 1218, 1230, 1266,
                 1290, 1302, 1326, 1330, 1410, 1482, 1518, 1554, 1590, 1610, 1722, 1830, 1914,
                 2310, 2730, 3570, 3990)
REPLAY_SIZES = (12, 16)
RECOMPUTED_IN_FULL = (2310, 8610)       # every divisor level: verify_gamma0_2310.py, verify_gamma0_8610.py
# summary counts of the family table
TABLE_LEVELS = 543
FAMILY_LEVELS = 542
FAMILY_ABOVE_880 = 190
FAMILY_LARGEST = 8610
FAMILY_CLASSES = 9078
FAMILY_CLASSES_ABOVE_880 = 5248
# recomputation counts quoted in README.md
TABLE_ROWS_ABOVE_880 = 191
RECOMPUTED_ROWS = 75
RECOMPUTED_ROWS_ABOVE_880 = 35
GROUPS_RECOMPUTED = 8
GROUPS_RECOMPUTED_ABOVE_880 = 30


def read_table(path):
    rows = {}
    with open(path) as handle:
        header = handle.readline().rstrip("\n").split("\t")
        if header != ["level", "kappa", "classes", "size", "bound"]:
            raise RuntimeError("unexpected header")
        for line in handle:
            cells = line.rstrip("\n").split("\t")
            if len(cells) != 5 or not all(re.fullmatch(r"[1-9][0-9]*", c) for c in cells[:4]):
                raise RuntimeError("malformed row: %r" % line)
            level, kappa, classes, size, bound = cells
            if int(level) in rows:
                raise RuntimeError("level %s occurs twice" % level)
            if not re.fullmatch(r"0\.[0-9]{4}", bound):
                raise RuntimeError("level %s: the bound is not of the form 0.dddd" % level)
            rows[int(level)] = (int(kappa), int(classes), int(size), bound)
    return rows


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify family_certificates.tsv and replay selected rows.")
    parser.add_argument("--table", help="path to family_certificates.tsv")
    args = parser.parse_args(argv)
    table_path = pathlib.Path(args.table) if args.table is not None else pathlib.Path(__file__).with_name(TABLE)
    rows = read_table(table_path)
    expected = [n for n in run_family_certificates.family(Fraction(KAPPA_BOUND)) if n not in OPEN_LEVELS]
    if sorted(rows) != expected:
        raise RuntimeError("the levels of the table are not those with kappa <= %d" % KAPPA_BOUND)
    for level in expected:
        kappa, classes, size, bound = rows[level]
        primes = level_certificates.prime_factors(level)
        if kappa != run_family_certificates.kappa(level):
            raise RuntimeError("wrong kappa at level %d" % level)
        if classes != 2 ** (len(primes) + 1):
            raise RuntimeError("wrong class count at level %d" % level)
        if size not in run_family_certificates.SIZES:
            raise RuntimeError("no certificate recorded at level %d" % level)
    family = [n for n in expected if all(d in rows for d in divisors(n))]
    above = [n for n in family if n > 880]
    numbers = (len(rows), len(family), len(above), max(family),
               sum(rows[n][1] for n in family), sum(rows[n][1] for n in above))
    if numbers != (TABLE_LEVELS, FAMILY_LEVELS, FAMILY_ABOVE_880, FAMILY_LARGEST,
                   FAMILY_CLASSES, FAMILY_CLASSES_ABOVE_880):
        raise RuntimeError("the numbers of the statement do not hold: %r" % (numbers,))
    print("table: %d levels with kappa <= %d, each with a recorded certificate" % (len(rows), KAPPA_BOUND))
    print("family: %d levels have all their divisors in the table; %d of them exceed 880, the largest is %d"
          % (len(family), len(above), max(family)))

    expected_replay = tuple(sorted(n for n, (_, _, sz, _) in rows.items() if n > 880 and sz <= max(REPLAY_SIZES)))
    if tuple(REPLAY_LEVELS) != expected_replay:
        raise RuntimeError(
            "REPLAY_LEVELS does not match all table rows with level > 880 and size <= %d" % max(REPLAY_SIZES)
        )

    shared = {}
    engines = {size: TraceEngine(level_certificates.DELTA, 2 * size - 1, shared) for size in REPLAY_SIZES}
    for level in REPLAY_LEVELS:
        if level not in family or level <= 880:
            raise RuntimeError("level %d is not a level of the family above 880" % level)
        found = None
        for size in REPLAY_SIZES:
            results = level_certificates.certify_level(engines[size], level, size)
            engines[size].release_atoms()
            value, ok = level_certificates.worst_bound(results)
            if ok:
                found = (size, positivity_certificate.decimal_upper(value, 4))
                break
        if found != rows[level][2:]:
            raise RuntimeError("level %d does not reproduce: %r instead of %r" % (level, found, rows[level][2:]))
    table_above = sum(1 for n in rows if n > 880)
    print("replayed %d of the %d rows of levels above 880 (sizes up to %d): all reproduce"
          % (len(REPLAY_LEVELS), table_above, max(REPLAY_SIZES)))

    recomputed = set(REPLAY_LEVELS)
    for top in RECOMPUTED_IN_FULL:
        recomputed.update(divisors(top))
    if not recomputed <= set(rows):
        raise RuntimeError("a recomputed level is not in the table")
    groups = [n for n in above if all(d in recomputed for d in divisors(n))]
    groups_above = [n for n in above if all(d in recomputed or d <= 880 for d in divisors(n))]
    numbers = (table_above, len(recomputed), sum(1 for n in recomputed if n > 880), len(groups), len(groups_above))
    if numbers != (TABLE_ROWS_ABOVE_880, RECOMPUTED_ROWS, RECOMPUTED_ROWS_ABOVE_880,
                   GROUPS_RECOMPUTED, GROUPS_RECOMPUTED_ABOVE_880):
        raise RuntimeError("the numbers of the README on recomputed rows do not hold: %r" % (numbers,))
    print("the verification scripts recompute %d rows, %d of them above 880; of the %d groups above 880,"
          " %d have all their rows recomputed and %d have all their rows above 880 recomputed"
          % (numbers[1], numbers[2], len(above), numbers[3], numbers[4]))
    print("PASS: family table")
    return 0


if __name__ == "__main__":
    sys.exit(main())
