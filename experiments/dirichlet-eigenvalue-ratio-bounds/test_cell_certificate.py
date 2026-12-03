"""The finder produces pairs that the exact check accepts, and none where a real set lives."""
from fractions import Fraction as Fr

import pytest

pytest.importorskip('clarabel')

from cell_certificate import Finder  # noqa: E402
from cover_interval import cover  # noqa: E402
from exact_check import check_pair  # noqa: E402
from known_domains import Fields, evaluate, rectangle  # noqa: E402
from moment_model import Model  # noqa: E402
from verify_cover import covers_box  # noqa: E402

BETA, AL, BB = Fr(7, 5), (Fr(1), Fr(1)), (Fr(1), Fr(1, 2))


def test_finder_returns_an_exactly_checked_pair_for_a_cell_far_from_any_solution():
    finder = Finder(Model(BETA), AL, BB, Fr(19, 10), Fr(2), Fr(17, 5), Fr(33, 10))
    cell = (Fr(0), Fr(1, 2), Fr(0), Fr(1), Fr(0), Fr(1))
    pair, _ = finder.certify(cell)
    assert pair is not None
    k_lo, k_hi = check_pair(Model(BETA), AL, BB, Fr(19, 10), Fr(2), Fr(17, 5), Fr(33, 10), cell, pair)
    assert k_lo > 0 and k_hi > 0


def test_cover_of_an_interval_covers_the_parameter_box():
    finder = Finder(Model(BETA), AL, BB, Fr(19, 10), Fr(2), Fr(17, 5), Fr(33, 10))
    cells, stats = cover(finder)
    assert cells is not None and stats['cells'] == len(cells)
    assert covers_box([cell for cell, _ in cells])


def test_finder_finds_no_pair_for_the_cell_of_a_rectangle_below_its_third_eigenvalue():
    fields = Fields(rectangle(1.5, 320), BETA, AL, BB)
    model = Model(BETA)
    values = fields.unknowns(model)
    p, m, c = evaluate(model.overlap_u2(BB, 'x'), values), values['m'], values['c']
    x = Fr(fields.x).limit_denominator(10 ** 6)
    t = Fr(fields.t - 0.01).limit_denominator(10 ** 6)
    cell = tuple(Fr(v).limit_denominator(10 ** 4) for v in (p - 0.05, p + 0.05, m - 0.005, min(m + 0.005, 1.0), 0.0, c + 0.05))
    pair, _ = Finder(model, AL, BB, x, x, t, t).certify(cell)
    assert pair is None


def test_cover_fails_below_the_third_eigenvalue_of_a_rectangle():
    fields = Fields(rectangle(1.5, 320), BETA, AL, BB)
    x = Fr(fields.x).limit_denominator(10 ** 6)
    t = Fr(fields.t - 0.01).limit_denominator(10 ** 6)
    cells, _ = cover(Finder(Model(BETA), AL, BB, x, x, t, t), max_cells=300)
    assert cells is None
