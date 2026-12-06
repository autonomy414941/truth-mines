"""Unit tests of the building blocks (run with pytest or directly)."""
import os
import tempfile
from fractions import Fraction

import ball
import level_certificates
import positivity_certificate
import reduced_forms
import run_family_certificates
import spline_basis
import verify_family_table
from class_trace import TraceEngine, local_factor, regulator_sums


def raises(error, fn, *args):
    try:
        fn(*args)
    except error:
        return True
    return False


def test_ball_operations_enclose_exact_values():
    a = ball.from_fraction(1, 3)
    b = ball.from_fraction(-2, 7)
    for got, exact in ((ball.add(a, b), Fraction(1, 21)), (ball.mul(a, b), Fraction(-2, 21)),
                       (ball.sub(a, b), Fraction(13, 21)), (ball.div(a, b), Fraction(-7, 6))):
        assert Fraction(got[0], ball.ONE) <= exact <= Fraction(got[1], ball.ONE)
        assert got[1] - got[0] < 16
    root = ball.sqrt(ball.from_int(2))
    assert root[0] ** 2 <= 2 * ball.ONE ** 2 <= root[1] ** 2


def test_log_and_exp_are_inverse_within_the_enclosure():
    x = ball.from_fraction(1234567, 1000)
    back = ball.exp(ball.log(x))
    assert back[0] <= x[0] and x[1] <= back[1]


def test_reduced_forms_of_discriminant_five_and_forty():
    assert reduced_forms.indefinite_reduced_forms(5) == [(1, 1, 1)]
    assert sorted(reduced_forms.indefinite_reduced_forms(40)) == [(1, 6, 1), (2, 4, 3), (3, 2, 3)]


def test_regulator_of_discriminant_five_is_log_of_the_squared_golden_ratio():
    value = ball.mid_float(regulator_sums(5)[1])
    assert abs(value - 0.9624236501192069) < 1e-15


def test_kronecker_symbol_at_two_and_at_odd_primes():
    assert [reduced_forms.kronecker(d, 2) for d in (17, 5, 12)] == [1, -1, 0]
    assert [reduced_forms.kronecker(d, 7) for d in (2, 3, 21)] == [1, -1, 0]


def test_local_factor_counts_roots_and_sieves():
    # discriminant 5: no root modulo 2, two roots modulo 11
    assert local_factor(5, 1, (11,), (), True) == 2
    assert local_factor(5, 1, (2,), (), True) == 0
    assert local_factor(5, 1, (), (11,), True) == 0
    assert local_factor(5, 1, (), (2,), True) == -1
    assert local_factor(5, 1, (), (2,), False) == 0


def test_spline_basis_values_at_zero_and_between_knots():
    basis = spline_basis.SplineBasis(Fraction(1, 4), 6)
    assert basis.value_at_zero[0] == Fraction(1, 6)
    assert basis.value_at_zero[1] == Fraction(1, 24)
    assert basis.value_at_zero[2] == 0
    values = dict(basis.values_at(ball.from_fraction(1, 8)))
    exact = Fraction(1, 4) * spline_basis.beta_exact(Fraction(1, 2))
    assert Fraction(values[0][0], ball.ONE) <= exact <= Fraction(values[0][1], ball.ONE)


def test_level_one_has_two_classes_and_both_get_a_certificate():
    engine = TraceEngine(level_certificates.DELTA, 23)
    results = level_certificates.certify_level(engine, 1, 12)
    assert [(signs, parity) for signs, parity, _ in results] == [((), 0), ((), 1)]
    assert all(result["certified"] for _, _, result in results)
    bound, ok = level_certificates.worst_bound(results)
    assert ok and bound < Fraction(1, 100)


def test_family_is_ordered_and_contains_its_divisors():
    family = run_family_certificates.family(Fraction(6))
    assert family[:8] == [1, 2, 3, 5, 6, 7, 10, 11]
    assert run_family_certificates.kappa(2310) == 30
    members = set(family)
    for level in family:
        assert all(d in members for d in range(1, level + 1) if level % d == 0)


def test_decimal_upper_rounds_up():
    assert positivity_certificate.decimal_upper(Fraction(1, 3), 4) == "0.3334"
    assert positivity_certificate.decimal_upper(Fraction(1, 2), 4) == "0.5000"


def test_divisor_levels_of_six_get_certificates():
    engine = TraceEngine(level_certificates.DELTA, 23)
    rows = level_certificates.certify_divisors(engine, 6, {}, 12)
    assert [(level, classes, size) for level, classes, size, _ in rows] == [(1, 2, 12), (2, 4, 12), (3, 4, 12), (6, 8, 12)]
    assert all(bound < 1 for _, _, _, bound in rows)


def test_table_reader_accepts_a_row_and_rejects_a_bound_outside_the_format():
    header = "level\tkappa\tclasses\tsize\tbound\n"
    with tempfile.TemporaryDirectory() as folder:
        good = os.path.join(folder, "good.tsv")
        with open(good, "w") as handle:
            handle.write(header + "6\t1\t8\t12\t0.0001\n")
        assert verify_family_table.read_table(good) == {6: (1, 8, 12, "0.0001")}
        for row in ("6\t1\t8\t12\t-9\n", "6\t1\t8\t12\t1.0000\n", "6\t1\t8\t0\tnone\n"):
            bad = os.path.join(folder, "bad.tsv")
            with open(bad, "w") as handle:
                handle.write(header + row)
            assert raises(RuntimeError, verify_family_table.read_table, bad)


def test_quadratic_form_refuses_a_short_trace_vector():
    vector = [ball.from_int(1)] * 4
    assert raises(ValueError, positivity_certificate.quadratic_form, vector, [Fraction(1)] * 3)


def test_spline_basis_refuses_a_knot_spacing_outside_its_range():
    assert raises(ValueError, spline_basis.SplineBasis, Fraction(1, 128), 4)
    assert raises(ValueError, spline_basis.SplineBasis, Fraction(1), 4)


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
    print("all tests pass")
