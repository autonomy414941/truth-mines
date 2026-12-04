"""Tests for the disconnection certificates (needs python-flint, numpy, sympy and pynauty)."""
import json
import os
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from unittest import mock

import numpy as np

import enumerate_constructible
from separate import Analysis, check, crossing_pairs, interval_pairs, kernel

TSUKAMOTO = [("line", 2, 0), ("meet", 0, 3, 1, 4), ("line", 2, 1), ("meet", 0, 6, 1, 3), ("line", 0, 1),
             ("meet", 6, 8, 2, 5), ("meet", 3, 4, 7, 8), ("meet", 0, 9, 3, 4), ("meet", 2, 5, 0, 10)]


class CertificateTests(unittest.TestCase):
    def test_tsukamoto_bracket_factors_as_published(self):
        a = Analysis(TSUKAMOTO)
        const, entries = a.structure[(8, 11, 12)]
        self.assertEqual(sorted(key for key, _ in entries),
                         ["2*p0 - 1", "p0*p2 - p1*p2 + 2*p1 - 1", "p2"])

    def test_tsukamoto_kernel_is_the_pair_of_new_factors(self):
        a = Analysis(TSUKAMOTO)
        (v,) = kernel(a)
        self.assertEqual([key for j, key in enumerate(a.keys) if v >> j & 1],
                         ["2*p0 - 1", "p0*p2 - p1*p2 + 2*p1 - 1"])

    def test_crossing_finds_an_exact_certificate_for_tsukamoto(self):
        a = Analysis(TSUKAMOTO)
        p1, p2, reasons = crossing_pairs(a, np.random.default_rng(1))[0]
        self.assertIn(("opposite signs", "2*p0 - 1"), reasons)
        self.assertEqual(check(a, p1, p2), reasons)

    def test_check_rejects_points_with_different_chirotopes(self):
        a = Analysis(TSUKAMOTO)
        p = [Fraction(51, 100), Fraction(51, 100), Fraction(-1)]
        q = [Fraction(1, 5), Fraction(3, 5), Fraction(-1)]
        self.assertEqual(check(a, p, q), [])

    def test_one_parameter_construction_with_distinct_interval_chirotopes_is_connected(self):
        a = Analysis([("line", 0, 1), ("meet", 0, 2, 1, 3), ("meet", 2, 4, 3, 5)])
        self.assertEqual(interval_pairs(a), [])


class EnumerationTests(unittest.TestCase):
    def test_enumeration_counts_classes_up_to_nine_points(self):
        with tempfile.TemporaryDirectory() as out, redirect_stdout(StringIO()) as printed:
            with mock.patch("sys.argv", ["enumerate_constructible.py", "9", "3", out, "1"]):
                enumerate_constructible.main()
            certificates = os.path.getsize(os.path.join(out, "certificates.jsonl"))
        counts = {d["n"]: d["classes"] for d in map(json.loads, printed.getvalue().splitlines())}
        self.assertEqual(counts, {5: 3, 6: 7, 7: 16, 8: 37, 9: 203})
        self.assertEqual(certificates, 0)


if __name__ == "__main__":
    unittest.main()
