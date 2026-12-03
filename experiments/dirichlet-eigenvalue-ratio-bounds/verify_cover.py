"""Check certificates.json.gz exactly and print the bounds it proves.

For every interval [x_lo, x_hi] of x = lambda2/lambda1 the file gives numbers t_lo, t_hi and
cells of the parameters (p, m, c).  This script checks, in exact rational arithmetic, that

  * the intervals are adjacent and reach from X_START to X_END,
  * the cells of each interval cover  p >= 0, 0 <= m <= 1, 0 <= c <= 1,
  * every cell carries a certificate pair that exact_check.check_pair accepts.

Every check raises exact_check.Rejected when it fails; none is an assert statement, so the
checks also run under `python -O`.

Then no bounded domain of the plane has lambda3/lambda1 >= t(x), where t is the affine function
through (x_lo, t_lo) and (x_hi, t_hi), for x in that interval.  With the two results quoted in
README.md for x outside [X_START, X_END] this gives the printed bounds.

usage: python verify_cover.py [certificates.json.gz]
"""
import gzip
import json
import math
import re
import sys
from fractions import Fraction as Fr

from exact_check import check_pair, require
from moment_model import Model

RATIONAL = re.compile(r'-?[0-9]+(/[0-9]+)?')

X_END = Fr(2539, 1000)      # above the Ashbaugh-Benguria bound 2.5387... for lambda2/lambda1
X_SPLIT = Fr(2248, 1000)    # from here on the reciprocal-gap inequality is the better bound


def rational(text):
    """Only strings such as "-12/5" count as numbers; a JSON number would pass through a float."""
    require(isinstance(text, str) and RATIONAL.fullmatch(text) is not None, 'not a rational: %r' % (text,))
    return Fr(text)


def matrix(flat_entries):
    require(isinstance(flat_entries, list), 'a matrix is a list of entries')
    n = (math.isqrt(8 * len(flat_entries) + 1) - 1) // 2
    require(n * (n + 1) // 2 == len(flat_entries), 'not the upper triangle of a square matrix')
    rows, it = [[None] * n for _ in range(n)], iter(flat_entries)
    for i in range(n):
        for j in range(i, n):
            rows[i][j] = rows[j][i] = rational(next(it))
    return rows


def load(cert):
    return {'Z': [matrix(z) for z in cert['Z']], 'nu': {k: rational(v) for k, v in cert['nu'].items()},
            'mu': [rational(v) for v in cert['mu']]}


def covers_box(cells):
    """Do the cells cover [0, infinity) x [0, 1] x [0, 1]?  A cell is (p_lo, p_hi, m_lo, m_hi,
    c_lo, c_hi) with p_hi = None for an unbounded cell."""
    if not cells:
        return False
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
    x_lo, x_hi = (rational(v) for v in interval['x'])
    t_lo, t_hi = (rational(v) for v in interval['t'])
    al, bb = tuple(rational(v) for v in interval['al']), tuple(rational(v) for v in interval['bb'])
    require(len(al) == 2 and len(bb) == 2, 'two weights for each trial function')
    model = Model(rational(interval['beta']))
    cells = []
    for entry in interval['cells']:
        cell = tuple(None if v is None else rational(v) for v in entry['cell'])
        require(len(cell) == 6 and all(v is not None for i, v in enumerate(cell) if i != 1),
                'only the upper bound of p may be missing')
        check_pair(model, al, bb, x_lo, x_hi, t_lo, t_hi, cell, (load(entry['lo']), load(entry['hi'])))
        cells.append(cell)
    require(len(cells) > 0 and covers_box(cells), 'the cells do not cover the parameter box')
    return x_lo, x_hi, t_lo, t_hi, len(cells)


def yang_upper(x, digits=9):
    """A rational number >= 1 + x + sqrt(2x - (1 + x^2)/2), the bound of Yang's inequality."""
    d = 2 * x - (1 + x * x) / 2
    require(d >= 0, 'Yang\'s bound is not defined here')
    scale = 10 ** digits
    root = Fr(math.isqrt(d.numerator * scale * scale // d.denominator) + 1, scale)
    require(root * root >= d, 'the square root bound failed')
    return 1 + x + root


def bessel_partial_sum(order, point, last):
    """The sum for k <= last of the series  J_order(point) / (point/2)^order
    = sum over k of (-y)^k / (k! (k + order)!),  y = (point/2)^2.  The terms after `last` alternate
    and decrease in size, so the whole sum lies between this partial sum and the next one."""
    y = (point / 2) ** 2
    require(y < (last + 2) * (last + 2 + order), 'the terms of the series do not decrease yet')
    return sum((-y) ** k / (math.factorial(k) * math.factorial(k + order)) for k in range(last + 1))


def bessel_ratio_upper():
    """A rational number above (j_{1,1}/j_{0,1})^2, for the first positive zeros of J_0 and J_1."""
    lo, hi = Fr(24048, 10000), Fr(38318, 10000)
    # J_1 > 0 on (0, lo], by the first two terms of its series, so J_0 decreases there from 1;
    # J_0(lo) > 0 then gives j_{0,1} > lo
    require((lo / 2) ** 2 < 2 and bessel_partial_sum(0, lo, 11) > 0, 'j_{0,1} > 2.4048 not shown')
    # J_1 > 0 near 0 and J_1(hi) < 0 give j_{1,1} < hi
    require(bessel_partial_sum(1, hi, 12) < 0, 'j_{1,1} < 3.8318 not shown')
    return (hi / lo) ** 2


def bounds(rows):
    """rows: checked (x_lo, x_hi, t_lo, t_hi, cells), adjacent.  Returns (third, total): upper
    bounds for lambda3/lambda1 and (lambda2 + lambda3)/lambda1 over all bounded planar domains."""
    rows = sorted(rows)
    require(len(rows) > 0, 'no interval')
    for a, b in zip(rows, rows[1:]):
        require(a[1] == b[0], 'intervals are not adjacent')
    require(rows[-1][1] >= X_END, 'the intervals stop before X_END')
    require(bessel_ratio_upper() < X_END, 'X_END is not above the Ashbaugh-Benguria constant')
    x_start = rows[0][0]
    # Yang's bound and its sum with x increase on [1, 2]
    require(1 < x_start <= 2, 'the first interval must start in (1, 2]')
    yang = yang_upper(x_start)
    third = max([yang] + [max(r[2], r[3]) for r in rows])
    total = max([x_start + yang] + [max(r[0] + r[2], r[1] + r[3]) for r in rows])
    return third, total


def reciprocal_gap_upper(x, k):
    """The bound y <= 1 + (k - 1)(x - 1) / (2(x - 1) - (k - 1)) that follows from
    1/(x - 1) + 1/(y - 1) >= 2/(K - 1) when K <= k; the right side increases with k."""
    require(2 * (x - 1) > k - 1, 'the reciprocal-gap inequality gives no bound at this x')
    return 1 + (k - 1) * (x - 1) / (2 * (x - 1) - (k - 1))


def bounds_with_reciprocal_gap(rows, split=X_SPLIT):
    """The two bounds when, for x >= split, the certificates are replaced by the reciprocal-gap
    inequality (Li, Tang, Zhang, arXiv:2607.01135).  With K = (j_{1,1}/j_{0,1})^2 >= x, that
    bound for y and its sum with x both decrease in x on [split, K]: the derivative of the sum
    is 1 - ((K - 1)/(2(x - 1) - (K - 1)))^2 <= 0 for x <= K.  So their values at `split` bound
    them from there on."""
    bounds(rows)
    rows = sorted(rows)
    x_start = rows[0][0]
    require(x_start <= split <= rows[-1][1], 'the split point is outside the intervals')
    k = bessel_ratio_upper()
    gap = reciprocal_gap_upper(split, k)
    yang = yang_upper(x_start)
    third, total = [yang, gap], [x_start + yang, split + gap]
    for x_lo, x_hi, t_lo, t_hi, _ in rows:
        if x_lo >= split:
            continue
        if x_hi > split:
            t_hi = t_lo + (split - x_lo) / (x_hi - x_lo) * (t_hi - t_lo)
            x_hi = split
        third += [t_lo, t_hi]
        total += [x_lo + t_lo, x_hi + t_hi]
    return max(third), max(total)


if __name__ == '__main__':
    from pathlib import Path
    if len(sys.argv) > 1:
        path = Path(sys.argv[1])
    else:
        here = Path(__file__).resolve().parent
        path = here / 'certificates.json.gz'
        if not path.is_file() and (here / 'certificates.json').is_file():
            path = here / 'certificates.json'
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', encoding='utf-8') as f:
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
    third_gap, total_gap = bounds_with_reciprocal_gap(rows)
    print('with the reciprocal-gap inequality for x >= %s as a third cited theorem:' % X_SPLIT)
    print('lambda3/lambda1 <= %s = %.6f' % (third_gap, float(third_gap)))
    print('(lambda2 + lambda3)/lambda1 <= %s = %.6f' % (total_gap, float(total_gap)))
