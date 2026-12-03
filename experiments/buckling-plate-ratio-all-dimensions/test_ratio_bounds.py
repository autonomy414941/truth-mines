from fractions import Fraction

import ratio_bounds as rb


def test_buckling_bound_in_the_plane_is_seventeen_eighths():
    assert rb.buckling_excess_enclosure(2) == (Fraction(9, 8), Fraction(9, 8))


def test_buckling_enclosure_brackets_the_bound():
    for n in (3, 7, 50):
        low, high = rb.buckling_excess_enclosure(n)
        assert low < high < low + Fraction(1, 10 ** 9)
        assert rb.buckling_excess_below(n, high)
        assert not rb.buckling_excess_below(n, low)


def test_buckling_bound_is_below_hile_and_yeh():
    assert rb.hile_yeh_buckling_excess(2) == Fraction(3, 2)
    assert rb.hile_yeh_buckling_excess(3) == Fraction(28, 25)
    assert all(rb.buckling_excess_below(n, rb.hile_yeh_buckling_excess(n)) for n in range(1, 200))


def test_plate_test_accepts_the_rational_constant():
    assert all(rb.plate_test(n, rb.plate_rational_constant(n)) for n in range(2, 200))


def test_plate_test_rejects_constants_outside_the_range():
    assert not rb.plate_test(3, Fraction(9, 4))
    assert not rb.plate_test(3, Fraction(15, 4))
    assert not rb.plate_test(3, Fraction(37, 10))


def test_plate_best_constant_is_the_last_one_that_passes():
    for n in (2, 3, 10):
        best = rb.plate_best_constant(n)
        assert rb.plate_test(n, best)
        assert not rb.plate_test(n, best + Fraction(1, 10 ** 6))
        assert best > rb.plate_rational_constant(n)
    assert rb.round_up(rb.plate_bound(2, rb.plate_best_constant(2))) == '5.640119'
    assert rb.round_up(rb.plate_bound(3, rb.plate_best_constant(3))) == '3.987621'


def test_plate_rational_bound_values():
    assert rb.plate_rational_bound(2) == Fraction(311, 55)
    assert rb.plate_rational_bound(3) == Fraction(427, 107)


def test_comparison_with_the_root_of_hile_and_yeh():
    assert rb.below_hile_yeh_plate(2, Fraction('7.1027'))
    assert not rb.below_hile_yeh_plate(2, Fraction('7.1028'))
    assert rb.hile_yeh_plate_root_below(3) == Fraction('4.791878')
    assert all(rb.below_hile_yeh_plate(n, rb.plate_rational_bound(n)) for n in range(2, 200))
    assert all(rb.plate_rational_bound(n) < Fraction(v) for n, v in rb.HILE_YEH_PRINTED_PLATE.items())


def test_round_up_never_rounds_down():
    assert rb.round_up(Fraction('1.2345671')) == '1.234568'
    assert rb.round_up(Fraction('1.234567')) == '1.234567'
    assert rb.round_up(Fraction(17, 8), 3) == '2.125'


def test_the_root_of_the_cubic_is_the_least_value_of_the_bound_of_hile_and_yeh():
    for n in (2, 3, 5, 10, 100):
        root = float(rb.hile_yeh_plate_root_below(n, 9))
        sigma = (root - 1) / (2 * root + 1)
        assert abs(rb.hile_yeh_plate_function(n, sigma) - root) < 1e-8
        least = min(rb.hile_yeh_plate_function(n, k / 2000) for k in range(1, 4001))
        assert root - 1e-8 < least < root + 1e-5
