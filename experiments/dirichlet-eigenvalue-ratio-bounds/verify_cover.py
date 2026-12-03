"""Check certificates.json.gz exactly and print the bounds it proves.

For every interval [x_lo, x_hi] of x = lambda2/lambda1 the file gives numbers t_lo, t_hi and
cells of the parameters (p, m, c).  This script checks, in exact rational arithmetic, that

  * the intervals are adjacent and reach from X_START to X_END,
  * the cells of each interval cover  p >= 0, 0 <= m <= 1, 0 <= c <= 1,
  * every cell carries a certificate pair that exact_check.check_pair accepts.

Then no bounded open set of the plane has lambda3/lambda1 >= t(x), where t is the affine function
through (x_lo, t_lo) and (x_hi, t_hi), for x in that interval.  With the two results quoted in
README.md for x outside [X_START, X_END] this gives the printed bounds.

usage: python verify_cover.py [certificates.json.gz]
"""
import gzip
import json
import math
import sys
from fractions import Fraction as Fr

from exact_check import check_pair
from moment_model import Model

X_END = Fr(2539, 1000)      # above the Ashbaugh-Benguria bound 2.5387... for lambda2/lambda1


def matrix(flat_entries):
    n = (math.isqrt(8 * len(flat_entries) + 1) - 1) // 2
    assert n * (n + 1) // 2 == len(flat_entries)
    rows, it = [[None] * n for _ in range(n)], iter(flat_entries)
    for i in range(n):
        for j in range(i, n):
            rows[i][j] = rows[j][i] = Fr(next(it))
    return rows


def load(cert):
    return {'Z': [matrix(z) for z in cert['Z']], 'nu': {k: Fr(v) for k, v in cert['nu'].items()},
            'mu': [Fr(v) for v in cert['mu']]}


def covers_box(cells):
    """Do the cells cover [0, infinity) x [0, 1] x [0, 1]?  A cell is (p_lo, p_hi, m_lo, m_hi,
    c_lo, c_hi) with p_hi = None for an unbounded cell."""
    far = max([c[0] for c in cells] + [c[1] for c in cells if c[1] is not None]) + 1
    boxes = [(c[0], far if c[1] is None else c[1]) + tuple(c[2:]) for c in cells]
    if not any(c[1] is None for c in cells):
        return False
    cuts = []
    for axis, (lo, hi) in enumerate(((Fr(0), far), (Fr(0), Fr(1)), (Fr(0), Fr(1)))):
        pts = {lo, hi}
        for b in boxes:
            pts.update(v for v in (b[2 * axis], b[2 * axis + 1]) if lo < v < hi)
        cuts.append(sorted(pts))
    for i in range(len(cuts[0]) - 1):
        for j in range(len(cuts[1]) - 1):
            for k in range(len(cuts[2]) - 1):
                piece = (cuts[0][i], cuts[0][i + 1], cuts[1][j], cuts[1][j + 1], cuts[2][k], cuts[2][k + 1])
                if not any(all(b[2 * a] <= piece[2 * a] and piece[2 * a + 1] <= b[2 * a + 1]
                               for a in range(3)) for b in boxes):
                    return False
    # beyond `far` only the unbounded cells remain; together they must cover the unit square
    tails = [(Fr(0), Fr(1)) + tuple(c[2:]) for c in cells if c[1] is None and c[0] <= far]
    square = []
    for axis in (1, 2):
        pts = {Fr(0), Fr(1)}
        for b in tails:
            pts.update(v for v in (b[2 * axis], b[2 * axis + 1]) if 0 < v < 1)
        square.append(sorted(pts))
    for j in range(len(square[0]) - 1):
        for k in range(len(square[1]) - 1):
            if not any(b[2] <= square[0][j] and square[0][j + 1] <= b[3]
                       and b[4] <= square[1][k] and square[1][k + 1] <= b[5] for b in tails):
                return False
    return True


def check_interval(interval):
    """Return (x_lo, x_hi, t_lo, t_hi, number of cells) after checking everything."""
    x_lo, x_hi = (Fr(v) for v in interval['x'])
    t_lo, t_hi = (Fr(v) for v in interval['t'])
    al, bb = tuple(Fr(v) for v in interval['al']), tuple(Fr(v) for v in interval['bb'])
    model = Model(Fr(interval['beta']))
    cells = []
    for entry in interval['cells']:
        cell = tuple(None if v is None else Fr(v) for v in entry['cell'])
        assert len(cell) == 6
        check_pair(model, al, bb, x_lo, x_hi, t_lo, t_hi, cell, (load(entry['lo']), load(entry['hi'])))
        cells.append(cell)
    assert covers_box(cells), 'the cells do not cover the parameter box'
    return x_lo, x_hi, t_lo, t_hi, len(cells)


def yang_upper(x, digits=9):
    """A rational number >= 1 + x + sqrt(2x - (1 + x^2)/2), the bound of Yang's inequality."""
    d = 2 * x - (1 + x * x) / 2
    assert d >= 0
    scale = 10 ** digits
    root = Fr(math.isqrt(d.numerator * scale * scale // d.denominator) + 1, scale)
    assert root * root >= d
    return 1 + x + root


def bounds(rows):
    """rows: checked (x_lo, x_hi, t_lo, t_hi, cells), adjacent.  Returns (third, total): upper
    bounds for lambda3/lambda1 and (lambda2 + lambda3)/lambda1 over all bounded open planar sets."""
    rows = sorted(rows)
    for a, b in zip(rows, rows[1:]):
        assert a[1] == b[0], 'intervals are not adjacent'
    assert rows[-1][1] >= X_END
    x_start = rows[0][0]
    assert 1 < x_start <= 2          # Yang's bound and its sum with x increase on [1, 2]
    yang = yang_upper(x_start)
    third = max([yang] + [max(r[2], r[3]) for r in rows])
    total = max([x_start + yang] + [max(r[0] + r[2], r[1] + r[3]) for r in rows])
    return third, total


if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else 'certificates.json.gz'
    with gzip.open(path) as f:
        data = json.load(f)
    rows = []
    for interval in data['intervals']:
        row = check_interval(interval)
        rows.append(row)
        print('x in [%s, %s]: lambda3/lambda1 < %.5f at x_lo, %.5f at x_hi; %d cells checked' % (
            row[0], row[1], float(row[2]), float(row[3]), row[4]), flush=True)
    third, total = bounds(rows)
    print('all %d certificate pairs accepted' % sum(r[4] for r in rows))
    print('lambda3/lambda1 <= %s = %.6f' % (third, float(third)))
    print('(lambda2 + lambda3)/lambda1 <= %s = %.6f' % (total, float(total)))
