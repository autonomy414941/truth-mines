"""Unit tests of the reader for the answers of fixed_complex_homology (standard library only)."""
import unittest

import homology_answers


class ReadTest(unittest.TestCase):
    def test_reads_an_acyclic_complex_and_a_complex_with_cycles(self):
        text = "7 OK\n9 CYCLE 1 2 1 4\n9 CYCLE 1 2 2 4\n"
        self.assertEqual(homology_answers.read(text, {"7": 3, "9": 3}),
                         {"7": [], "9": [(1, [1, 4]), (1, [2, 4])]})

    def test_reads_the_cycle_of_the_complex_without_vertices(self):
        self.assertEqual(homology_answers.read("0 CYCLE 0 1 0\n", {"0": 2}), {"0": [(0, [0])]})

    def test_rejects_a_missing_answer(self):
        with self.assertRaises(ValueError):
            homology_answers.read("7 OK\n", {"7": 3, "9": 3})

    def test_rejects_an_answer_that_was_not_asked_for(self):
        with self.assertRaises(ValueError):
            homology_answers.read("7 OK\n8 OK\n", {"7": 3})

    def test_rejects_a_repeated_or_extended_ok(self):
        for text in ("7 OK\n7 OK\n", "7 OK extra\n", "7 OK\n7 CYCLE 1 1 1\n",
                     "7 CYCLE 1 1 1\n7 OK\n"):
            with self.assertRaises(ValueError):
                homology_answers.read(text, {"7": 3})

    def test_rejects_a_cycle_that_does_not_fit(self):
        for text in ("7 CYCLE 1 2 1\n", "7 CYCLE 1 1 3\n", "7 CYCLE 1 1 8\n", "7 CYCLE 1 1 x\n",
                     "7 CYCLE 1 2 1 1\n", "7 CYCLE 1 1 1\n7 CYCLE 2 1 3\n",
                     "7 CYCLE 1 1 1\n7 CYCLE 1 1 2\n7 CYCLE 1 1 4\n7 CYCLE 1 2 1 2\n",
                     "7 CYCLE 1 1 1\n7 CYCLE 1 1 1\n", "7 CYCLE +1 1 1\n",
                     "7 CYCLE 1 0_1 1\n", "7 CYCLE 1 1 \u0661\n",
                     "7 BOUNDARY 1 1 1\n", "7\n"):
            with self.assertRaises(ValueError):
                homology_answers.read(text, {"7": 3})


if __name__ == "__main__":
    unittest.main()
