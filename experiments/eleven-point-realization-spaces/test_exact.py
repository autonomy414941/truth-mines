from fractions import Fraction

import sympy

from exact import X, real_roots, sqrt_sign


def test_real_roots_are_ordered_and_separated_across_polynomials():
    roots = real_roots((X**2 - 2) * (X**3 - X - 1), X**2 - 2, 2 * X - 3)
    assert [str(r.m.as_expr()) for r in roots] == ["x**2 - 2", "x**3 - x - 1", "x**2 - 2", "2*x - 3"]
    assert all(a.hi < b.lo for a, b in zip(roots, roots[1:]))


def test_sign_at_a_real_algebraic_number():
    neg_sqrt2, plastic, sqrt2, three_halves = real_roots((X**2 - 2) * (X**3 - X - 1) * (2 * X - 3))
    assert sqrt2.sign(X - sympy.Rational(141, 100)) == 1
    assert sqrt2.sign(X**2 - 2) == 0
    assert plastic.sign(X**2 - 2) == -1
    assert neg_sqrt2.sign(X**3 - X - 1) == -1
    assert three_halves.sign(X**3 - X - 1) == 1


def test_sign_of_u_plus_v_sqrt_d():
    assert sqrt_sign(Fraction(-3), Fraction(2), Fraction(2)) == -1
    assert sqrt_sign(Fraction(-3), Fraction(3), Fraction(2)) == 1
    assert sqrt_sign(Fraction(1), Fraction(-1), Fraction(1)) == 0


def test_rational_root_at_the_end_of_its_interval_is_kept():
    from fractions import Fraction

    import flint

    from plane_cells import refine

    q = flint.fmpq_poly([-1, 2])  # 2x - 1, root 1/2
    assert refine((Fraction(1, 2), Fraction(1), q, 0), Fraction(1, 64))[:2] == (Fraction(1, 2), Fraction(1, 2))
    assert refine((Fraction(0), Fraction(1, 2), q, 0), Fraction(1, 64))[:2] == (Fraction(1, 2), Fraction(1, 2))


def test_a_factor_vanishing_on_a_line_is_found_without_rabinowitsch():
    import sympy

    from curves import vanishes_on, vanishes_on_by_rabinowitsch

    x, y = sympy.symbols("x y")
    G = list(sympy.groebner([x ** 2, x * y], x, y, order="lex"))  # the line x = 0 with an embedded point
    assert vanishes_on(G, [x, y], x)
    assert not vanishes_on(G, [x, y], y)
    assert vanishes_on_by_rabinowitsch(G, [x, y], x, 20)


def test_an_outer_time_limit_ends_its_block_even_while_an_inner_one_is_open():
    import time

    import pytest

    from curves import OutOfTime, TimeLimit

    outer, inner = TimeLimit(0.05), TimeLimit(5)
    start = time.monotonic()
    with pytest.raises(OutOfTime) as info:
        with outer:
            try:
                with inner:
                    time.sleep(1)
            except OutOfTime as e:
                if e.limit is not inner:
                    raise
    assert info.value.limit is outer and time.monotonic() - start < 0.5


def test_an_inner_time_limit_ends_only_its_own_block():
    import time

    from curves import OutOfTime, TimeLimit

    outer, inner = TimeLimit(5), TimeLimit(0.05)
    caught = False
    with outer:
        try:
            with inner:
                time.sleep(1)
        except OutOfTime as e:
            caught = e.limit is inner
        time.sleep(0.1)
    assert caught and TimeLimit.open_limits == []


def test_an_outer_time_limit_that_ends_with_an_inner_one_is_raised():
    import time

    import pytest

    from curves import OutOfTime, TimeLimit

    outer, inner = TimeLimit(0.05), TimeLimit(0.05)
    with pytest.raises(OutOfTime) as info:
        with outer:
            try:
                with inner:
                    time.sleep(1)
            except OutOfTime as e:
                if e.limit is not inner:
                    raise
            time.sleep(1)
    assert info.value.limit is outer


def test_a_time_limit_works_again_when_reused():
    import time

    import pytest

    from curves import OutOfTime, TimeLimit

    limit = TimeLimit(0.02)
    for _ in range(2):
        with pytest.raises(OutOfTime):
            with limit:
                time.sleep(0.5)
    assert TimeLimit.open_limits == []
