"""exact_check.py and verify_cover.py accept the shipped certificates and reject damaged ones."""
import copy
import gzip
import json
from fractions import Fraction as Fr
from pathlib import Path

import pytest

from exact_check import check_pair, is_positive_definite
from moment_model import Model
from verify_cover import bounds, check_interval, covers_box, load, yang_upper

HERE = Path(__file__).parent


@pytest.fixture(scope='module')
def intervals():
    with gzip.open(HERE / 'certificates.json.gz') as f:
        return json.load(f)['intervals']


def first_cell(interval):
    entry = interval['cells'][0]
    args = dict(model=Model(Fr(interval['beta'])), al=tuple(Fr(v) for v in interval['al']),
                bb=tuple(Fr(v) for v in interval['bb']), x_lo=Fr(interval['x'][0]), x_hi=Fr(interval['x'][1]),
                t_lo=Fr(interval['t'][0]), t_hi=Fr(interval['t'][1]),
                cell=tuple(None if v is None else Fr(v) for v in entry['cell']))
    return args, (load(entry['lo']), load(entry['hi']))


def test_positive_definite_test_accepts_a_positive_definite_matrix():
    assert is_positive_definite([[Fr(2), Fr(-1)], [Fr(-1), Fr(2)]])


def test_positive_definite_test_rejects_singular_and_indefinite_matrices():
    assert not is_positive_definite([[Fr(1), Fr(1)], [Fr(1), Fr(1)]])
    assert not is_positive_definite([[Fr(1), Fr(2)], [Fr(2), Fr(1)]])
    assert not is_positive_definite([[Fr(0), Fr(0)], [Fr(0), Fr(1)]])


def test_check_pair_accepts_a_shipped_pair_and_returns_positive_constants(intervals):
    args, pair = first_cell(intervals[0])
    k_lo, k_hi = check_pair(pair=pair, **args)
    assert k_lo > 0 and k_hi > 0


def test_check_pair_rejects_a_pair_after_one_entry_changes(intervals):
    args, pair = first_cell(intervals[0])
    damaged = copy.deepcopy(pair)
    damaged[0]['Z'][0][2][3] += Fr(1, 10 ** 9)
    damaged[0]['Z'][0][3][2] += Fr(1, 10 ** 9)
    with pytest.raises(AssertionError):
        check_pair(pair=damaged, **args)


def test_check_pair_rejects_a_pair_for_a_smaller_bound(intervals):
    args, pair = first_cell(intervals[0])
    args['t_lo'] -= Fr(1, 100)
    with pytest.raises(AssertionError):
        check_pair(pair=pair, **args)


def test_check_pair_rejects_ends_whose_shared_multipliers_differ(intervals):
    args, pair = first_cell(intervals[0])
    # the certificate of the lower end, used at both ends of a degenerate interval, is a valid
    # pair; it stops being one when the upper end is a different point
    args_point = dict(args, x_hi=args['x_lo'], t_hi=args['t_lo'])
    check_pair(pair=(pair[0], copy.deepcopy(pair[0])), **args_point)
    other = copy.deepcopy(pair[1])
    other['nu']['Y'] += Fr(1, 10 ** 6)
    with pytest.raises(AssertionError):
        check_pair(pair=(pair[0], other), **args)


def test_cells_of_a_shipped_interval_cover_the_parameter_box(intervals):
    cells = [tuple(None if v is None else Fr(v) for v in e['cell']) for e in intervals[0]['cells']]
    assert covers_box(cells)


def test_cover_test_rejects_a_missing_cell_and_a_missing_tail(intervals):
    cells = [tuple(None if v is None else Fr(v) for v in e['cell']) for e in intervals[0]['cells']]
    assert not covers_box(cells[1:])
    assert not covers_box([c for c in cells if c[1] is not None])
    unit = (Fr(0), Fr(1))
    assert covers_box([(Fr(0), Fr(2)) + unit + unit, (Fr(2), None) + unit + unit])
    assert not covers_box([(Fr(0), Fr(2)) + unit + unit, (Fr(3), None) + unit + unit])
    assert not covers_box([(Fr(0), Fr(2)) + unit + (Fr(0), Fr(1, 2)), (Fr(2), None) + unit + unit])


def test_yang_upper_bound_is_above_the_root_and_close_to_it():
    x = Fr(3, 2)
    value = yang_upper(x)
    root = value - 1 - x
    assert root * root >= 2 * x - (1 + x * x) / 2
    assert (root - Fr(1, 10 ** 8)) ** 2 < 2 * x - (1 + x * x) / 2


def test_bounds_takes_the_largest_value_over_the_intervals_and_the_yang_range():
    rows = [(Fr(3, 2), Fr(2), Fr(37, 10), Fr(33, 10), 1), (Fr(2), Fr(2539, 1000), Fr(33, 10), Fr(14, 5), 1)]
    third, total = bounds(rows)
    assert third == Fr(37, 10)
    assert total == Fr(2539, 1000) + Fr(14, 5)
    with pytest.raises(AssertionError):
        bounds(rows[:1])


def test_certificate_file_proves_the_stated_bounds(intervals):
    rows = [check_interval(interval) for interval in intervals]
    third, total = bounds(rows)
    assert rows[0][0] == Fr(1512, 1000)
    assert third < Fr(3688, 1000)
    assert total < Fr(5275, 1000)
