"""Exact check of the upper bounds on lambda_2/lambda_1 for the buckling problem and the clamped
plate on every bounded open set of the plane.  Standard library only.

usage: python3 verify_bounds.py certificates.json[.gz]

The file holds, for each problem, lam1, the bound t, and cells: intervals lo <= kappa <= hi of the
number kappa of ratio_system.py, the first with no lo and the last with no hi, each with a
certificate that the system of that cell has no solution.  If lambda_2 > t lambda_1 held on some
set, the moments of its first eigenfunction would solve the system of the cell that contains its
kappa.  So lambda_2 <= t lambda_1 on every set.
"""
import gzip
import json
import re
import sys
from fractions import Fraction as Fr

from exact_check import Rejected, check_point, require
from ratio_system import KINDS, Model

RATIONAL = re.compile(r'-?[0-9]+(/[0-9]+)?\Z')


def rational(text):
    """A fraction from its exact decimal text; a JSON number would have been rounded on reading."""
    require(isinstance(text, str) and RATIONAL.match(text) is not None, 'not a fraction: %r' % (text,))
    num, _, den = text.partition('/')
    require(den == '' or int(den) != 0, 'zero denominator')
    return Fr(int(num), int(den) if den else 1)


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return json.load(f)


def symmetric(rows, n):
    """A symmetric matrix from the rows of its lower triangle."""
    require(isinstance(rows, list) and len(rows) == n, 'a multiplier has the wrong size')
    for i, row in enumerate(rows):
        require(isinstance(row, list) and len(row) == i + 1, 'a multiplier has the wrong shape')
    low = [[rational(v) for v in row] for row in rows]
    return [[low[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]


def end(text):
    return None if text is None else rational(text)


def check_cell(models, t, cell):
    """Check the certificate of one cell; return its ends (lo, hi)."""
    require(isinstance(cell, dict), 'a cell is an object')
    lo, hi = end(cell.get('lo')), end(cell.get('hi'))
    require(lo is not None or hi is not None, 'a cell needs an end')
    two_ends = lo is not None and hi is not None
    require(not two_ends or lo < hi, 'an empty cell')
    psd, eq, ineq = system = models[two_ends].system(t, lo, hi)
    z = cell.get('Z')
    require(isinstance(z, list) and len(z) == len(psd), 'wrong number of matrix multipliers')
    nu, mu = cell.get('nu'), cell.get('mu')
    require(isinstance(nu, dict) and isinstance(mu, list), 'multipliers missing')
    cert = {'Z': [symmetric(rows, len(block)) for rows, block in zip(z, psd)],
            'nu': {name: rational(v) for name, v in nu.items()}, 'mu': [rational(v) for v in mu]}
    check_point(system, cert)
    return lo, hi


def bound(kind, data):
    """Check all cells of one problem and that they cover every value of kappa; return t."""
    require(isinstance(data, dict), 'the data of a problem are an object')
    lam1, t = rational(data.get('lam1')), rational(data.get('t'))
    require(lam1 > 0 and t > 1, 'lam1 must be positive and t must exceed 1')
    models = {False: Model(kind, lam1, 1), True: Model(kind, lam1, 2)}
    cells = data.get('cells')
    require(isinstance(cells, list) and cells, 'no cells')
    ends = [check_cell(models, t, cell) for cell in cells]
    low = [hi for lo, hi in ends if lo is None]
    require(low, 'no cell without a lower end')
    reach = max(low)                                 # every kappa <= reach is in a checked cell
    rest = sorted(((lo, hi) for lo, hi in ends if lo is not None), key=lambda cell: cell[0])
    for lo, hi in rest:
        require(lo <= reach, 'the cells leave a gap above %s' % reach)
        if hi is None:
            return t
        reach = max(reach, hi)
    raise Rejected('no cell without an upper end')


def main(path):
    data = load(path)
    require(isinstance(data, dict) and set(data) == set(KINDS), 'the file must hold both problems')
    for kind in KINDS:
        t = bound(kind, data[kind])
        print('%s: %d cells checked' % (kind, len(data[kind]['cells'])))
        print('%s: lambda_2/lambda_1 <= %s = %.6f on every bounded open set of the plane' % (kind, t, float(t)))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    try:
        main(sys.argv[1])
    except Rejected as err:
        sys.exit('REJECTED: %s' % err)
