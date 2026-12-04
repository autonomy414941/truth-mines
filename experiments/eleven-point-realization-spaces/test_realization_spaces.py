import sympy

from realization_spaces import dimension

x, y, z = sympy.symbols("x y z")


def test_dimension_counts_a_line_with_an_embedded_point():
    G = list(sympy.groebner([x * y, y ** 2], x, y, order="lex"))
    assert dimension(G, [x, y]) == 1


def test_dimension_of_a_point_is_zero():
    G = list(sympy.groebner([x - 1, y - 2, z + 3], x, y, z, order="lex"))
    assert dimension(G, [x, y, z]) == 0


def test_dimension_of_a_surface_in_space_is_two():
    G = list(sympy.groebner([x * y - z], x, y, z, order="lex"))
    assert dimension(G, [x, y, z]) == 2


def test_row_without_frame_marks_gets_the_first_frame_in_lex_order():
    from realization_spaces import Matroid
    framed = Matroid.from_row("**0**0" + "0" + "*" * 19)  # 6 elements, only (0, 1, 2) dependent
    bare = Matroid.from_row(framed.row()[6:])
    assert (bare.frame, bare.nonbases) == ((0, 1, 3, 4), framed.nonbases)
