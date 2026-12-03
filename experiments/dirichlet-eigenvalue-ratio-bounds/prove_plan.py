"""Write certificates.json.gz: for every interval of the plan, a bound t(x) on lambda3/lambda1
that is affine in x = lambda2/lambda1, and a cover of the parameter box by cells that each carry
an exactly checked certificate pair.

The plan fixes, for each interval of x, the exponent beta and the weights al1, b1 of the trial
functions (moment_model.py).  The values of t at the two ends are found by bisection
(node_values.py) and raised by a small margin until the interval gets a full cover.

usage: python prove_plan.py [processes]
"""
import gzip
import json
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

from cell_certificate import Finder
from cover_interval import cover
from moment_model import Model
from node_values import node_value

OUTPUT = 'certificates.json.gz'
# x_lo, x_hi, beta, al1, b1
PLAN = [
    ('1512/1000', '153/100', '3/2', '3/4', '1/16'),
    ('153/100', '156/100', '3/2', '3/4', '1/16'),
    ('156/100', '16/10', '3/2', '3/4', '1/16'),
    ('16/10', '17/10', '7/5', '1', '1/4'),
    ('17/10', '18/10', '7/5', '1', '1/4'),
    ('18/10', '19/10', '7/5', '1', '1/2'),
    ('19/10', '2', '7/5', '1', '1/2'),
    ('2', '21/10', '7/5', '1', '1/2'),
    ('21/10', '22/10', '7/5', '1', '1/2'),
    ('22/10', '23/10', '7/5', '1', '1'),
    ('23/10', '24/10', '7/5', '1', '1'),
    ('24/10', '25/10', '7/5', '1', '1'),
    ('25/10', '2539/1000', '7/5', '1', '1'),
]


def flat(matrix):
    return [str(matrix[i][j]) for i in range(len(matrix)) for j in range(i, len(matrix))]


def dump(cert):
    return {'Z': [flat(z) for z in cert['Z']], 'nu': {k: str(v) for k, v in cert['nu'].items()},
            'mu': [str(v) for v in cert['mu']]}


def prove_interval(row):
    x_lo, x_hi, beta, al1, b1 = (Fr(v) for v in row)
    ends = [node_value(beta, al1, b1, x)[0] for x in (x_lo, x_hi)]
    margin = Fr(1, 1024)
    while True:
        t_lo, t_hi = ends[0] + margin, ends[1] + margin
        finder = Finder(Model(beta), (Fr(1), al1), (Fr(1), b1), x_lo, x_hi, t_lo, t_hi)
        cells, stats = cover(finder, max_cells=3000)
        if cells is not None:
            break
        margin *= 2
        if margin > Fr(1, 8):
            raise RuntimeError('no cover for %s' % (row,))
    print('x [%s, %s]: t %.5f .. %.5f, margin %s, %d cells' % (
        x_lo, x_hi, float(t_lo), float(t_hi), margin, len(cells)), flush=True)
    return {'x': [str(x_lo), str(x_hi)], 't': [str(t_lo), str(t_hi)], 'beta': str(beta),
            'al': ['1', str(al1)], 'bb': ['1', str(b1)],
            'cells': [{'cell': [None if v is None else str(v) for v in cell],
                       'lo': dump(pair[0]), 'hi': dump(pair[1])} for cell, pair in cells]}


if __name__ == '__main__':
    processes = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    with Pool(processes) as pool:
        intervals = pool.map(prove_interval, PLAN, chunksize=1)
    data = json.dumps({'intervals': intervals}, separators=(',', ':'), sort_keys=True).encode()
    with open(OUTPUT, 'wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', mtime=0, filename='') as out:
            out.write(data)
    print('wrote %s: %d intervals, %d cells' % (OUTPUT, len(intervals), sum(len(i['cells']) for i in intervals)))
