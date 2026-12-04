import sympy

import classify_low_dimension
import curves
from classify_low_dimension import classify, classify_matroid, semidefinite
from classify_two_parameters import classify as classify_two
from realization_spaces import Matroid

# 10-element cores with the 3-lines property (Corey-Luber data, frame marked by the first ten characters)
RIGID_TWO_POINTS = ("**0*00000*0******0******0**********0****************0************0**********0********0***0*******************0"
                    "********0****0******")
RATIONAL_ARCS = ("**0*00*0000******0******0***0******0*0*****************0*************************0******0*************************0"
                 "****0*****0****")
QUADRATIC_CURVE = ("**00**00000******0******0**********0********0*******0*********************0***************0*************0"
                   "****************0*0******")
# 11-element core whose curve has degree 3 and 4 in its two variables in the frame of the row
CUBIC_CURVE = ("**0*00000*00******0******0**********0********0*******0*********************0*****************0****************"
               "0*************0*********************************00**********0*****")
# 11-element core whose quadratic curve has an isolated real point
ISOLATED_POINT = ("**00**000000******0******0**********0********0*******0***********************0************0*******************"
                  "******0************0***************************0****0*****0*******")
# 11-element core with the system p0^2 + p0 p1 + p1^2 = 0 in three free variables, real only on p0 = p1 = 0
DEFINITE_QUADRIC = ("*0*0*00*0000******0******0***0*******************************0*********************0********0*****************"
                  "***0*******0*****************************0**0********************0")

TWELVE_POINTS = [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 2, 4], ["meet", 1, 2, 6, 7],
                 ["meet", 2, 3, 4, 8], ["meet", 3, 4, 5, 8], ["meet", 3, 8, 5, 9]]
THIN_SECTOR = [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 1, 2], ["meet", 2, 4, 5, 6],
               ["meet", 1, 8, 2, 5], ["meet", 0, 8, 7, 9]]


def test_rigid_core_has_two_realizations_with_distinct_chirotopes():
    r = classify(RIGID_TWO_POINTS)
    assert (r["status"], r["dimension"], r["components"], r["chirotopes"]) == ("decided", 0, 2, 2)


def test_core_on_a_rational_curve_has_six_arcs_with_distinct_chirotopes():
    r = classify(RATIONAL_ARCS)
    assert (r["status"], r["kinds"], r["chirotopes"]) == ("decided", {"rational arcs": 6}, 6)


def test_core_on_a_quadratic_curve_has_eight_components_with_distinct_chirotopes():
    r = classify(QUADRATIC_CURVE)
    assert (r["status"], r["kinds"], r["chirotopes"]) == ("decided", {"curve components": 8}, 8)


def test_twelve_point_example_is_split():
    assert classify_two(TWELVE_POINTS)["status"] == "split"


def test_eleven_point_class_with_a_thin_sector_is_connected():
    r = classify_two(THIN_SECTOR)
    assert (r["status"], r["points"]) == ("connected", 11)


def test_eleven_point_class_joined_only_along_the_other_axis_is_connected():
    steps = [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 4, 6], ["meet", 2, 3, 5, 7],
             ["meet", 2, 5, 4, 8], ["meet", 0, 9, 2, 7]]
    r = classify_two(steps)
    assert (r["status"], r["exchanged"]) == ("connected", True)


def test_core_on_a_curve_of_higher_degree_has_ten_components_with_distinct_chirotopes():
    r = classify(CUBIC_CURVE)
    assert "frame" not in r
    assert (r["status"], r["kinds"], r["chirotopes"]) == ("decided", {"components of curves of higher degree": 10}, 10)


def test_curve_of_higher_degree_in_another_frame_is_quadratic_with_the_same_components():
    m = Matroid.from_row(CUBIC_CURVE)
    r = classify_matroid(Matroid(m.n, (0, 5, 6, 8), m.nonbases))
    assert (r["status"], r["kinds"], r["chirotopes"]) == ("decided", {"curve components": 10}, 10)


def test_general_curve_method_finds_the_components_of_a_quadratic_curve(monkeypatch):
    class NotQuadratic(curves.Quadratic):
        def __init__(self, piece):
            raise ValueError("not quadratic in a free variable")

    monkeypatch.setattr(classify_low_dimension, "Quadratic", NotQuadratic)
    r = classify(QUADRATIC_CURVE)
    assert (r["status"], r["kinds"], r["chirotopes"]) == ("decided", {"components of curves of higher degree": 8}, 8)


def test_general_curve_method_finds_an_isolated_point_of_a_curve(monkeypatch):
    class NotQuadratic(curves.Quadratic):
        def __init__(self, piece):
            raise ValueError("not quadratic in a free variable")

    quadratic = classify(ISOLATED_POINT)
    monkeypatch.setattr(classify_low_dimension, "Quadratic", NotQuadratic)
    general = classify(ISOLATED_POINT)
    assert (quadratic["status"], quadratic["components"], quadratic["chirotopes"]) == ("decided", 8, 8)
    assert (general["status"], general["components"], general["chirotopes"]) == ("decided", 8, 8)


def test_semidefinite_quadratics_are_recognized():
    x, y, z = sympy.symbols("x y z")
    cases = {x ** 2 + x * y + y ** 2: True, -(x - 1) ** 2 - y ** 2: True, x ** 2 + 2 * x + 1 + z ** 2: True,
             x ** 2 - y ** 2: False, x * y: False, x ** 2 - 1: False}
    assert {h: semidefinite(h, [x, y, z]) for h in cases} == cases


def test_core_on_a_definite_quadric_has_no_real_realization():
    r = classify(DEFINITE_QUADRIC)
    assert (r["status"], r["components"]) == ("decided", 0)
    assert r["kinds"]["semidefinite systems reduced to their singular points"] == 1
