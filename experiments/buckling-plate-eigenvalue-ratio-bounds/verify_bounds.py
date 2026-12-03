"""Exact check of the upper bounds on lambda_2/lambda_1 for the buckling problem and the clamped
plate on every nonempty bounded open set of the plane.  Standard library only.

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


def _no_number(text):
    raise Rejected('a JSON number, %s: every number must be a string' % text)


def _no_repeated_key(pairs):
    out = dict(pairs)
    require(len(out) == len(pairs), 'a JSON object repeats a key')
    return out


def load(path):
    """Read the file.  A JSON number anywhere, or an object that repeats a key, is rejected."""
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return json.load(f, parse_float=_no_number, parse_int=_no_number, parse_constant=_no_number,
                         object_pairs_hook=_no_repeated_key)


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
    require(isinstance(cell, dict) and set(cell) == {'lo', 'hi', 'Z', 'nu', 'mu'},
            'a cell is an object with the keys lo, hi, Z, nu, mu')
    lo, hi = end(cell['lo']), end(cell['hi'])
    require(lo is not None or hi is not None, 'a cell needs an end')
    two_ends = lo is not None and hi is not None
    require(not two_ends or lo < hi, 'an empty cell')
    psd, eq, ineq = system = models[two_ends].system(t, lo, hi)
    z, nu, mu = cell['Z'], cell['nu'], cell['mu']
    require(isinstance(z, list) and len(z) == len(psd), 'wrong number of matrix multipliers')
    require(isinstance(nu, dict) and isinstance(mu, list), 'multipliers missing')
    cert = {'Z': [symmetric(rows, len(block)) for rows, block in zip(z, psd)],
            'nu': {name: rational(v) for name, v in nu.items()}, 'mu': [rational(v) for v in mu]}
    check_point(system, cert)
    return lo, hi


def require_cover(ends):
    """Reject unless the closed cells (lo, hi), None for a missing end, cover the real line."""
    low = [hi for lo, hi in ends if lo is None]
    require(low, 'no cell without a lower end')
    reach = max(low)                                 # every kappa <= reach is in a cell
    for lo, hi in sorted(((lo, hi) for lo, hi in ends if lo is not None), key=lambda cell: cell[0]):
        require(lo <= reach, 'the cells leave a gap above %s' % reach)
        if hi is None:
            return
        reach = max(reach, hi)
    raise Rejected('no cell without an upper end')


def bound(kind, data):
    """Check all cells of one problem and that they cover every value of kappa; return t."""
    require(isinstance(data, dict) and set(data) == {'lam1', 't', 'cells'},
            'the data of a problem are an object with the keys lam1, t, cells')
    lam1, t = rational(data['lam1']), rational(data['t'])
    require(lam1 > 0 and t > 1, 'lam1 must be positive and t must exceed 1')
    models = {False: Model(kind, lam1, 1), True: Model(kind, lam1, 2)}
    cells = data['cells']
    require(isinstance(cells, list) and cells, 'no cells')
    require_cover([check_cell(models, t, cell) for cell in cells])
    return t


def main(path):
    data = load(path)
    require(isinstance(data, dict) and set(data) == set(KINDS), 'the file must hold both problems')
    for kind in KINDS:
        t = bound(kind, data[kind])
        print('%s: %d cells checked' % (kind, len(data[kind]['cells'])))
        print('%s: lambda_2/lambda_1 <= %s = %.6f on every nonempty bounded open set of the plane' % (kind, t, float(t)))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    try:
        main(sys.argv[1])
    except Rejected as err:
        sys.exit('REJECTED: %s' % err)
