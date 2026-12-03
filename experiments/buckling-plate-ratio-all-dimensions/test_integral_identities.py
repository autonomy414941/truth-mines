from fractions import Fraction

from integral_identities import failures, identities, integrals, shifted_origin
from product_functions import HINGED, ProductSum, example, poly, poly_integral


def test_integral_of_a_polynomial_over_the_interval():
    assert poly_integral(poly(1, 5, 3)) == 2 + 2
    assert poly_integral(poly(0, 0, 0, 7)) == 0


def test_integral_of_a_product_of_two_functions_on_the_square():
    x2 = ProductSum(2, [(poly(0, 0, 1), poly(1))])
    y2 = ProductSum(2, [(poly(1), poly(0, 0, 1))])
    assert x2.integral_with(y2) == Fraction(4, 9)
    assert (x2 + y2).laplacian().integral_with(ProductSum(2, [(poly(1), poly(1))])) == 16


def test_times_multiplies_by_a_polynomial_in_one_coordinate():
    f = ProductSum(2, [(poly(1), poly(1))]).times(1, poly(0, 1))
    assert f.derivative(1).integral_with(f.derivative(1)) == 4
    assert f.derivative(0).terms == []


def test_every_identity_holds_for_a_clamped_function_with_a_shifted_origin():
    for n in (2, 3):
        q = integrals(example(n), shifted_origin(n))
        assert failures(q) == []
        assert len(identities(q)) == 14 + 2 * n
        assert q['R'] < q['T']


def test_identities_that_need_a_vanishing_gradient_fail_for_a_hinged_function():
    q = integrals(example(3, HINGED), shifted_origin(3))
    failed = failures(q)
    assert failed[:3] == [
        'int Laplace(u) (x.grad u) = ((n-2)/2) int |grad u|^2',
        'sum_i int (Laplace(x_i u))^2 = int |x|^2 (Laplace u)^2 + 2n int |grad u|^2',
        'int Laplace(u) Laplace(|x|^2 u) = int |x|^2 (Laplace u)^2 - 4 int |grad u|^2']
    assert all(name.startswith('int (') or name.startswith('int |') for name in failed[3:])
    assert len(failed) == 7
