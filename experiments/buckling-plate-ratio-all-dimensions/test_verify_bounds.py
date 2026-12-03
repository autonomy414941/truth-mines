from polynomials import variables
from verify_bounds import algebra_checks, all_dimension_checks, dimension_row, main, positive_from_two


def test_every_algebraic_identity_holds():
    checks = algebra_checks()
    assert len({name for name, _ in checks}) == len(checks) == 15
    assert all(holds for _, holds in checks)


def test_every_fact_for_all_dimensions_holds():
    assert all(holds for _, holds in all_dimension_checks())


def test_positive_from_two_reads_the_coefficients_in_n_minus_two():
    n = variables('n')[0]
    assert positive_from_two(n * n - 3)
    assert not positive_from_two(n * n - 5)
    assert not positive_from_two(3 - n)


def test_dimension_row_checks_hold_and_the_row_shows_the_bounds():
    checks, row = dimension_row(3)
    assert all(holds for _, holds in checks)
    assert row.split(' | ')[1:] == ['2.120000', '1.872879', '4.791879', '3.990655', '3.987621', '3.347145']


def test_main_reports_success(capsys):
    assert main(['verify_bounds.py', '3']) == 0
    assert 'every check holds' in capsys.readouterr().out
