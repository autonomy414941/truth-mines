import collections

import flint

from plane_cells import Arrangement, simplest_between
from fractions import Fraction

CTX = flint.fmpz_mpoly_ctx.get(("x", "y"), "lex")
X, Y = CTX.gens()


def labels_by_signs(factors):
    out = collections.defaultdict(set)
    for signs, _, label in Arrangement(factors).components().values():
        out[signs].add(label)
    return out


def test_two_crossing_lines_give_four_connected_regions():
    groups = labels_by_signs([Y, Y - X - 1])
    assert len(groups) == 4
    assert all(len(v) == 1 for v in groups.values())


def test_region_between_tangent_curves_is_split_at_the_tangency():
    # y > 0 and y < x^2: two pieces, x < 0 and x > 0, which meet only at the origin
    groups = labels_by_signs([Y, Y - X**2])
    assert len(groups[(1, -1)]) == 2
    assert len(groups[(1, 1)]) == 1
    assert len(groups[(-1, -1)]) == 1


def test_outside_and_inside_of_a_circle():
    groups = labels_by_signs([X**2 + Y**2 - 1])
    assert {s: len(v) for s, v in groups.items()} == {(1,): 1, (-1,): 1}


def test_simplest_rational_between():
    assert simplest_between(Fraction(1, 3), Fraction(1, 2)) == Fraction(2, 5)
    assert simplest_between(Fraction(-65, 128), Fraction(-63, 128)) == Fraction(-1, 2)
    assert simplest_between(Fraction(2), Fraction(3)) == Fraction(5, 2)
