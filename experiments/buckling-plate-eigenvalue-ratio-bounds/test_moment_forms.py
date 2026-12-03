from fractions import Fraction as Fr

import moment_forms as mf
from exact_check import is_positive_definite
from ratio_system import Model

X, Y = {(1, 0): Fr(1)}, {(0, 1): Fr(1)}


def bump():
    """A polynomial that vanishes with its first and second derivatives on the boundary of the
    square [-1, 1]^2."""
    p = {(0, 0): Fr(1), (1, 0): Fr(1, 2), (0, 1): Fr(-1, 3), (1, 1): Fr(1)}
    for factor in ({(0, 0): Fr(1), (2, 0): Fr(-1)}, {(0, 0): Fr(1), (0, 2): Fr(-1)}):
        for _ in range(3):
            p = mf.pmul(p, factor)
    return p


def square_integral(p):
    return sum(c * Fr(4, (a + 1) * (b + 1)) for (a, b), c in p.items() if a % 2 == 0 and b % 2 == 0)


def derivatives(p):
    out = {}
    for be in mf.ORDERS:
        q = p
        for _ in range(be[0]):
            q = mf.pdiff(q, 0)
        for _ in range(be[1]):
            q = mf.pdiff(q, 1)
        out[be] = q
    return out


D = derivatives(bump())


def moment(key):
    mono, be, de = key
    return square_integral(mf.pmul({mono: Fr(1)}, mf.pmul(D[be], D[de])))


def value(form):
    return sum(c * moment(k) for k, c in form.items())


def as_polynomial(f):
    out = {}
    for be, q in f.items():
        out = mf.padd(out, mf.pmul(q, D[be]))
    return out


def test_every_identity_vanishes_on_a_function_with_compact_support():
    rows = mf.kinematic_identities(4)
    assert len(rows) == 18 * 15
    assert all(value(row) == 0 for row in rows)


def test_inner_equals_the_integral_of_the_product():
    f = mf.lap(mf.times({(2, 0): Fr(1), (0, 0): Fr(-3, 7)}))
    g = mf.grad(mf.times(mf.pmul(X, Y)), 1)
    assert value(mf.inner(f, g)) == square_integral(mf.pmul(as_polynomial(f), as_polynomial(g)))


def test_dirichlet_equals_the_integral_of_the_gradients():
    f, g = mf.times(X), mf.times({(0, 2): Fr(1)})
    direct = sum(square_integral(mf.pmul(as_polynomial(mf.grad(f, k)), as_polynomial(mf.grad(g, k)))) for k in (0, 1))
    assert value(mf.dirichlet(f, g)) == direct


def test_gram_matrix_of_a_function_is_positive_definite():
    for kind in ('buckling', 'plate'):
        model = Model(kind, Fr(15), 1)
        assert is_positive_definite([[value(f) for f in row] for row in model.gram])


def test_rayleigh_ritz_entries_equal_the_integrals_for_a_function():
    model = Model('plate', Fr(100), 2)
    t, lo, hi = Fr(5), Fr(1, 10), Fr(3, 10)
    ritz = model.ritz(t, lo, hi)
    u = bump()
    phi = mf.pmul({(2, 0): Fr(1), (0, 2): Fr(1), (0, 0): -(lo + hi) / 2}, u)
    lap = lambda p: mf.padd(mf.pdiff(mf.pdiff(p, 0), 0), mf.pdiff(mf.pdiff(p, 1), 1))
    direct = square_integral(mf.pmul(lap(phi), lap(phi))) / 100 - t * square_integral(mf.pmul(phi, phi))
    slack = (t - 1) * ((hi - lo) / 2) ** 2
    assert sum(c * (1 if k == mf.ONE else moment(k)) for k, c in ritz[3][3].items()) == direct + slack


def test_system_refuses_a_floating_point_number():
    model = Model('plate', Fr(100), 2)
    for args in ((5.0, Fr(1, 10), Fr(3, 10)), (Fr(5), 0.1, Fr(3, 10))):
        try:
            model.system(*args)
        except TypeError:
            continue
        raise AssertionError('accepted %r' % (args,))


def test_system_takes_integers_as_exact_numbers():
    model = Model('plate', 100, 2)
    assert model.system(5, 0, 1) == model.system(Fr(5), Fr(0), Fr(1))
