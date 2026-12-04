"""Tests for the independent certificate recheck (needs sympy only)."""
import unittest

from recheck_certificates import verify

TWELVE_POINTS = {
    "steps": [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 2, 4], ["meet", 1, 2, 6, 7],
              ["meet", 2, 3, 4, 8], ["meet", 3, 4, 5, 8], ["meet", 3, 8, 5, 9]],
    "p1": ["-1", "3/2"], "p2": ["-1", "5/2"],
    "reasons": [["opposite signs", "p0*p1 - p0 + 1"], ["opposite signs", "p0^2 - p1 + 1"]],
}

TSUKAMOTO = {
    "steps": [["line", 2, 0], ["meet", 0, 3, 1, 4], ["line", 2, 1], ["meet", 0, 6, 1, 3], ["line", 0, 1],
              ["meet", 6, 8, 2, 5], ["meet", 3, 4, 7, 8], ["meet", 0, 9, 3, 4], ["meet", 2, 5, 0, 10]],
    "p1": ["5001/10000", "5001/10000", "-101353057/100000000"],
    "p2": ["4999/10000", "4999/10000", "-101353057/100000000"],
    "reasons": [["opposite signs", "2*p0 - 1"], ["opposite signs", "p0*p2 - p1*p2 + 2*p1 - 1"]],
}


class VerifyCertificatesTests(unittest.TestCase):
    def test_accepts_the_twelve_point_example(self):
        self.assertTrue(verify(TWELVE_POINTS).startswith("ok: p0*p1 - p0 + 1 divides bracket (1, 10, 11)"))

    def test_accepts_tsukamotos_certificate(self):
        self.assertTrue(verify(TSUKAMOTO).startswith("ok: 2*p0 - 1"))

    def test_rejects_points_with_different_chirotopes(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, p2=["1/3", "5"])),
                         "the chirotopes at p1 and p2 differ by more than a reorientation")

    def test_rejects_points_on_a_curve_where_an_extra_bracket_vanishes(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, p1=["-1", "1"])),
                         "the zero set at p1 is not the set of identically vanishing brackets")

    def test_rejects_floating_point_polynomials(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, reasons=[["opposite signs", "1.0*p0*p1 - 1.0*p0 + 1"]])),
                         "no claimed polynomial divides a bracket and changes sign")

    def test_rejects_unknown_steps(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, steps=[["circle", 0, 1]] + TWELVE_POINTS["steps"][1:])),
                         "step 0 is malformed: ['circle', 0, 1]")

    def test_rejects_points_with_the_wrong_number_of_parameters(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, p1=["-1", "3/2", "0"])),
                         "p1 and p2 must have exactly 2 coordinates")

    def test_rejects_a_polynomial_that_divides_no_bracket(self):
        self.assertEqual(verify(dict(TWELVE_POINTS, reasons=[["opposite signs", "p0 + 1"]])),
                         "no claimed polynomial divides a bracket and changes sign")


if __name__ == "__main__":
    unittest.main()
