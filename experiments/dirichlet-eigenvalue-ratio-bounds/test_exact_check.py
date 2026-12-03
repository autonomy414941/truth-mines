"""exact_check.py and verify_cover.py accept the shipped certificates and reject damaged ones."""
import copy
import gzip
import json
from fractions import Fraction as Fr
from pathlib import Path

import pytest

from exact_check import Rejected, check_pair, is_positive_definite
from moment_model import Model
from verify_cover import (X_END, bessel_ratio_upper, bounds, bounds_with_reciprocal_gap, check_interval,
                          covers_box, load, rational, reciprocal_gap_upper, yang_upper)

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
    with pytest.raises(Rejected):
        check_pair(pair=damaged, **args)


def test_check_pair_rejects_a_pair_for_a_smaller_bound(intervals):
    args, pair = first_cell(intervals[0])
    args['t_lo'] -= Fr(1, 100)
    with pytest.raises(Rejected):
        check_pair(pair=pair, **args)


def doubled(cert):
    """Twice a certificate is a certificate of the same system, with other multipliers."""
    return {'Z': [[[2 * v for v in row] for row in z] for z in cert['Z']],
            'nu': {k: 2 * v for k, v in cert['nu'].items()}, 'mu': [2 * v for v in cert['mu']]}


def test_check_pair_rejects_valid_ends_whose_shared_multipliers_differ(intervals):
    args, pair = first_cell(intervals[0])
    at_hi = dict(args, x_lo=args['x_hi'], t_lo=args['t_hi'])
    check_pair(pair=(doubled(pair[1]), doubled(pair[1])), **at_hi)
    with pytest.raises(Rejected, match='shared'):
        check_pair(pair=(pair[0], doubled(pair[1])), **args)


def test_check_pair_rejects_one_value_of_x_with_two_values_of_t(intervals):
    args, pair = first_cell(intervals[0])
    with pytest.raises(Rejected, match='interval'):
        check_pair(pair=pair, **dict(args, x_hi=args['x_lo']))


def test_rational_reads_fraction_strings_and_rejects_json_numbers():
    assert rational('-12/5') == Fr(-12, 5)
    for value in (0.0, 1, '1e-9', '1.5', ' 1', None):
        with pytest.raises(Rejected):
            rational(value)


def test_bessel_ratio_upper_is_between_the_constant_and_the_end_of_the_range():
    assert Fr(25387, 10000) < bessel_ratio_upper() < X_END


def test_reciprocal_gap_bound_is_the_ball_value_at_the_ball_and_rejects_small_x():
    k = Fr(5, 2)
    assert reciprocal_gap_upper(k, k) == k
    assert reciprocal_gap_upper(Fr(2), k) == 4
    with pytest.raises(Rejected):
        reciprocal_gap_upper(Fr(7, 4), k)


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
    with pytest.raises(Rejected):
        bounds(rows[:1])


def test_certificate_file_proves_the_stated_bounds(intervals):
    rows = [check_interval(interval) for interval in intervals]
    assert rows[0][0] == Fr(1512, 1000)
    assert bounds(rows) == (Fr(3775663, 1024000), Fr(5400747, 1024000))


def test_reciprocal_gap_lowers_the_sum_bound_and_keeps_the_other(intervals):
    rows = [check_interval(interval) for interval in intervals]
    assert bounds_with_reciprocal_gap(rows) == (Fr(3775663, 1024000), Fr(1345251, 256000))
    third, total = bounds_with_reciprocal_gap(rows, Fr(23, 10))
    assert third == Fr(3775663, 1024000) and Fr(1345251, 256000) < total < Fr(5400747, 1024000)
    with pytest.raises(Rejected):
        bounds_with_reciprocal_gap(rows, Fr(3))
