"""The relations of moment_model.py hold on domains with known eigenfunctions."""
from fractions import Fraction as Fr

import numpy as np
import pytest

from known_domains import Fields, evaluate, evaluate_matrix, rectangle, right_isosceles_triangle, sector
from moment_model import Model

BETA, AL, BB = Fr(7, 5), (Fr(1), Fr(3, 2)), (Fr(1), Fr(7, 10))
# The integrands behave like a power 2 beta - 2 < 1 of the distance to the boundary, so the
# quadrature error falls only like n^-2.8; 320 nodes per direction leave about 3e-7.
NODES = 320
DOMAINS = {'rectangle 1.3': lambda: rectangle(1.3, NODES), 'rectangle 1.9': lambda: rectangle(1.9, NODES),
           'triangle': lambda: right_isosceles_triangle(NODES), 'sector': lambda: sector(3, NODES)}


@pytest.fixture(scope='module', params=sorted(DOMAINS))
def case(request):
    model = Model(BETA)
    fields = Fields(DOMAINS[request.param](), BETA, AL, BB)
    return model, fields, fields.unknowns(model)


def test_gram_matrix_of_the_model_equals_the_quadrature_gram_matrix(case):
    model, fields, values = case
    predicted = evaluate_matrix(model.gram(Fr(fields.x).limit_denominator(10 ** 12)), values)
    assert np.abs(predicted - fields.gram()).max() < 1e-6


def test_energy_formula_equals_the_quadrature_energy(case):
    model, fields, values = case
    for i in (0, 1):
        for j in (0, 1):
            for a in 'xy':
                for b in 'xy':
                    assert abs(evaluate(model.energy(i, a, j, b), values) - fields.energy(i, a, j, b)) < 1e-6


def test_true_values_satisfy_the_system_at_the_true_third_eigenvalue(case):
    model, fields, values = case
    p = evaluate(model.overlap_u2(BB, 'x'), values)
    m, c = values['m'], values['c']
    assert p >= 0 and c >= -1e-9 and 0 < m < 1
    cell = tuple(Fr(v).limit_denominator(10 ** 6) for v in (p - 0.01, p + 0.01, m - 0.001, m + 0.001, c - 0.01, c + 0.01))
    x, t = (Fr(v).limit_denominator(10 ** 12) for v in (fields.x, fields.t))
    psd, eq, ineq = model.system(AL, BB, x, t, cell)
    for block in psd:
        assert np.linalg.eigvalsh(evaluate_matrix(block, values)).min() > -1e-7
    for form in eq:
        assert abs(evaluate(form, values)) < 1e-7
    for name, form in ineq.items():
        assert evaluate(form, values) > -1e-7, name


def test_true_values_violate_the_trial_function_inequalities_above_the_third_eigenvalue(case):
    model, fields, values = case
    p = evaluate(model.overlap_u2(BB, 'x'), values)
    m, c = values['m'], values['c']
    exact = tuple(Fr(v).limit_denominator(10 ** 9) for v in (p, p, m, m, c, c))
    x = Fr(fields.x).limit_denominator(10 ** 12)
    worst = []
    for factor in (1.0, 3.0):
        t = Fr(fields.t * factor).limit_denominator(10 ** 12)
        _, _, ineq = model.system(AL, BB, x, t, exact)
        worst.append(min(evaluate(ineq[k], values) for k in ('Y', 'X', 'W')))
    assert worst[0] > -1e-7 and worst[1] < 0
