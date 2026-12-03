import pytest

pytest.importorskip('clarabel')

import level_one_relaxation as relaxation  # noqa: E402


def test_relaxation_in_the_plane_equals_the_proved_bounds():
    for kind in ('buckling', 'plate'):
        value, status, least = relaxation.value(kind, 2)
        assert status in ('Solved', 'AlmostSolved')
        assert abs(value - relaxation.proved_bound(kind, 2)) < 1e-6
        assert least > -1e-7


def test_monomials_are_listed_by_degree():
    assert relaxation.monomials(2, 2) == [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
