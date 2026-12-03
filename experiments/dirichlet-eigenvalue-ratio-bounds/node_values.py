"""Smallest t for which the parameter box at a single value of x = lambda2/lambda1 gets a full
cover of exactly checked cells, found by bisection.  The result only guides the choice of the
interval plan; the plan is proved by cover_interval.py and checked by verify_cover.py.

usage: python node_values.py beta al1 b1 x [x ...]      prints  x  t  cells
"""
import sys
from fractions import Fraction as Fr

from cell_certificate import Finder
from cover_interval import cover
from moment_model import Model


def node_value(beta, al1, b1, x, step=Fr(1, 2048), budget=400):
    lo, hi, cells = x, x + 3, None

    def covered(t):
        finder = Finder(Model(beta), (Fr(1), al1), (Fr(1), b1), x, x, t, t)
        found, stats = cover(finder, max_cells=budget)
        return None if found is None else stats['cells']

    cells = covered(hi)
    if cells is None:
        return None, None
    while hi - lo > step:
        mid = (lo + hi) / 2
        n = covered(mid)
        if n is None:
            lo = mid
        else:
            hi, cells = mid, n
    return hi, cells


if __name__ == '__main__':
    beta, al1, b1 = (Fr(a) for a in sys.argv[1:4])
    for x in sys.argv[4:]:
        t, cells = node_value(beta, al1, b1, Fr(x))
        print(x, t, cells, '# beta %s al1 %s b1 %s t = %s' % (beta, al1, b1, None if t is None else '%.5f' % float(t)), flush=True)
