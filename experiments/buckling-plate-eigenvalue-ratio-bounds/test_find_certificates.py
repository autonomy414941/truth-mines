from fractions import Fraction as Fr

import pytest

pytest.importorskip('clarabel')

import find_certificates as fc
from exact_check import check_point
from moment_forms import ONE


def test_certify_returns_a_certificate_that_the_exact_check_accepts():
    for lo, hi in ((None, Fr(13, 100)), (Fr(15, 100), Fr(16, 100))):
        job, cell, info = fc.attempt(('plate', Fr(51, 10), lo, hi))
        assert cell is not None, info
        finder = fc.finder('plate', 2 if lo is not None else 1)
        cert = {'Z': [[[Fr(rows[max(i, j)][min(i, j)]) for j in range(len(rows))] for i in range(len(rows))]
                      for rows in cell['Z']],
                'nu': {k: Fr(v) for k, v in cell['nu'].items()}, 'mu': [Fr(v) for v in cell['mu']]}
        assert check_point(finder.model.system(Fr(51, 10), lo, hi), cert) > 0


def test_certify_finds_nothing_for_a_bound_below_the_disk():
    job, cell, info = fc.attempt(('plate', Fr(4), Fr(15, 100), Fr(16, 100)))
    assert cell is None


def test_reduced_equations_contain_only_moments_of_the_gram_matrix():
    model = fc.finder('buckling', 2).model
    inside = set(model.keys) | {ONE}
    assert all(set(form) <= inside for form, _ in fc.reduced_equations(model))
