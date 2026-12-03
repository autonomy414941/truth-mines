"""Cover the parameter box of one interval of x by cells that each carry a certificate pair.

The parameters are p >= 0, 0 <= m <= 1, 0 <= c <= 1 (see moment_model.py).  The cover starts
from [0, p_tail] x [0, 1]^2 and the tail p >= p_tail, and halves a cell whenever no certificate
pair is found for it.
"""
import sys
import time
from fractions import Fraction as Fr

from cell_certificate import Finder
from moment_model import Model


def halves(cell, info, x, t, bb):
    """Split along the coordinate whose square is relaxed worst at the point that nearly solves
    the relaxed system; the choice affects only the size of the cover."""
    p_lo, p_hi, m_lo, m_hi, c_lo, c_hi = cell
    if p_hi is None:
        cut = 2 * p_lo
        return [(p_lo, cut, m_lo, m_hi, c_lo, c_hi), (cut, None, m_lo, m_hi, c_lo, c_hi)]
    width = {'p': float(p_hi - p_lo), 'm': float(m_hi - m_lo), 'c': float(c_hi - c_lo)}
    point, nu = info.get('point'), info.get('nu', {})
    if point is None:
        axis = max(width, key=width.get)
    else:
        at = {'p': float(bb[0]) * point['r_0_x'] + float(bb[1]) * point['r_1_x'], 'm': point['m'], 'c': point['c']}
        lo = {'p': float(p_lo), 'm': float(m_lo), 'c': float(c_lo)}
        gap = {k: max((at[k] - lo[k]) * (lo[k] + width[k] - at[k]), 1e-3 * width[k] ** 2) for k in width}
        floor = 1e-2 * max(nu.get('X', 0.0), nu.get('W', 0.0), 1e-9)
        nx, nw = max(nu.get('X', 0.0), floor), max(nu.get('W', 0.0), floor)
        err = {'p': nx * float(t - x) * gap['p'], 'm': nw * float(t - 1) * gap['m'],
               'c': nw * float(t - x) * gap['c']}
        axis = max(err, key=err.get)
    if axis == 'p':
        mid = (p_lo + p_hi) / 2
        return [(p_lo, mid, m_lo, m_hi, c_lo, c_hi), (mid, p_hi, m_lo, m_hi, c_lo, c_hi)]
    if axis == 'm':
        mid = (m_lo + m_hi) / 2
        return [(p_lo, p_hi, m_lo, mid, c_lo, c_hi), (p_lo, p_hi, mid, m_hi, c_lo, c_hi)]
    mid = (c_lo + c_hi) / 2
    return [(p_lo, p_hi, m_lo, m_hi, c_lo, mid), (p_lo, p_hi, m_lo, m_hi, mid, c_hi)]


def cover(finder, p_tail=Fr(4), max_cells=20000, min_width=Fr(1, 1 << 14)):
    """Return (cells, stats).  cells is a list of (cell, pair), or None if the cover failed."""
    (x, t), _ = finder.ends
    stack = [(Fr(0), p_tail, Fr(0), Fr(1), Fr(0), Fr(1)), (p_tail, None, Fr(0), Fr(1), Fr(0), Fr(1))]
    done, tried, rejected = [], 0, 0
    while stack:
        cell = stack.pop()
        tried += 1
        pair, info = finder.certify(cell)
        if pair is not None:
            done.append((cell, pair))
            continue
        rejected += 'rejected' in info
        widths = [cell[3] - cell[2], cell[5] - cell[4]] + ([] if cell[1] is None else [cell[1] - cell[0]])
        if tried > max_cells or min(widths) < min_width or (cell[1] is None and cell[0] > 1000):
            info.pop('point', None)
            return None, {'tried': tried, 'stuck': [None if v is None else float(v) for v in cell], 'info': info}
        stack.extend(halves(cell, info, x, t, finder.bb))
    return done, {'tried': tried, 'cells': len(done), 'rejected_after_rounding': rejected}


if __name__ == '__main__':
    beta, al1, b1 = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3])
    x_lo, x_hi, t_lo, t_hi = (Fr(a) for a in sys.argv[4:8])
    finder = Finder(Model(beta), (Fr(1), al1), (Fr(1), b1), x_lo, x_hi, t_lo, t_hi)
    start = time.time()
    cells, stats = cover(finder)
    print('beta %s al %s bb %s x [%s, %s] t [%s, %s]: %s %s  %.0f s' % (
        beta, al1, b1, x_lo, x_hi, t_lo, t_hi, 'COVERED' if cells is not None else 'FAILED', stats,
        time.time() - start), flush=True)
