"""Tests for the certificate checker and the refutation trees."""
import copy
import json
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fixed_point_certificate as certificates
import refutation_trees


def load(name):
    return json.loads((HERE / name).read_text())


class CoreCertificate(unittest.TestCase):
    def setUp(self):
        self.certificate = load("two-k5-core.json")

    def test_core_forces_its_two_values(self):
        checked = certificates.Checked(self.certificate)
        for ident, value in self.certificate["forced"]:
            with_value = checked.system()
            with_value.fixed[ident] = value
            self.assertIsNotNone(with_value.solve())
            with_other = checked.system()
            with_other.fixed[ident] = 1 - value
            self.assertIsNone(with_other.solve())

    def test_cover_that_is_no_inclusion_is_rejected(self):
        permutation = self.certificate["covers"][0][2]
        self.certificate["covers"][0][2] = permutation[1] + permutation[0] + permutation[2:]
        with self.assertRaises(ValueError):
            certificates.Checked(self.certificate)

    def test_term_with_another_class_is_rejected(self):
        term = self.certificate["equations"][0]["terms"][5]
        term[0] = (term[0] + 1) % len(self.certificate["classes"])
        with self.assertRaises(ValueError):
            certificates.Checked(self.certificate)

    def test_entry_that_names_no_listed_group_is_rejected(self):
        for index in (-1, len(self.certificate["groups"]), True):
            changed = copy.deepcopy(self.certificate)
            changed["equations"][0]["group"] = index
            with self.assertRaises(ValueError):
                certificates.Checked(changed)

    def test_rule_that_does_not_cover_the_group_is_rejected(self):
        self.certificate["groups"][0]["rules"][0]["element"] = "0123456789"
        with self.assertRaises(ValueError):
            certificates.Checked(self.certificate)


class HomologyEntries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = load("refutation-column-c.json")

    def test_column_c_has_no_solution(self):
        self.assertIsNone(certificates.Checked(self.certificate).system().solve())

    def test_column_c_has_a_solution_without_its_homology_entries(self):
        certificate = copy.deepcopy(self.certificate)
        certificate["homology"] = []
        self.assertIsNotNone(certificates.Checked(certificate).system().solve())

    def test_entry_whose_cycles_all_bound_is_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        certificate["homology"][0]["outside"] = []
        with self.assertRaises(ValueError):
            certificates.Checked(certificate)


class RefutationTrees(unittest.TestCase):
    # x0 = 1, x0 <= x1, x1 + x2 is even: every solution has x0 = x1 = x2 = 1.
    CONDITIONS = [("eq", 1, [(1, 0)]), ("le", 0, 1), ("mod", 2, 0, [(1, 1), (1, 2)])]

    def test_sequence_proves_the_forced_value(self):
        entries = refutation_trees.sequence(self.CONDITIONS, [(2, 1)])
        self.assertIn((2, 1), [(variable, value) for variable, value, _ in entries])
        self.assertTrue(refutation_trees.check_sequence(self.CONDITIONS, entries))

    def test_sequence_with_a_wrong_value_fails_the_test(self):
        entries = refutation_trees.sequence(self.CONDITIONS, [(2, 1)])
        wrong = [(variable, 1 - value if variable == 2 else value, tree)
                 for variable, value, tree in entries]
        self.assertFalse(refutation_trees.check_sequence(self.CONDITIONS, wrong))

    def test_tree_refutes_an_assignment_without_solution(self):
        tree = refutation_trees.Builder(self.CONDITIONS).build({2: 0})
        self.assertTrue(refutation_trees.check(self.CONDITIONS, {2: 0}, tree))
        self.assertFalse(refutation_trees.check(self.CONDITIONS, {2: 1}, tree))


if __name__ == "__main__":
    unittest.main()
