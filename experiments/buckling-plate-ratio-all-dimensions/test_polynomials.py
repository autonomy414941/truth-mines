from fractions import Fraction

import pytest

from polynomials import determinant3, variables


def test_product_of_polynomials_is_expanded():
    x, y = variables('x', 'y')
    assert (x + y) ** 2 == x * x + 2 * x * y + y * y
    assert (x + y) * (x - y) != x * x + y * y


def test_substitution_replaces_one_variable():
    x, y = variables('x', 'y')
    assert (x * x + y).subs('x', y + 1) == y * y + 3 * y + 1


def test_with_square_reduces_even_powers():
    r, n = variables('r', 'n')
    assert (r ** 3 + r * r).with_square('r', n) == n * r + n


def test_by_power_splits_by_the_exponent_of_a_variable():
    x, y = variables('x', 'y')
    parts = (3 * x * x * y + x * x + 5).by_power('x')
    assert parts[2] == 3 * y + 1
    assert parts[0].number() == 5


def test_number_refuses_a_polynomial_that_is_not_constant():
    x = variables('x')[0]
    assert (x - x + Fraction(1, 2)).number() == Fraction(1, 2)
    with pytest.raises(ValueError):
        (x + 1).number()


def test_determinant_of_a_diagonal_matrix_is_the_product():
    x, y, z = variables('x', 'y', 'z')
    assert determinant3([[x, 0, 0], [0, y, 0], [0, 0, z]]) == x * y * z
