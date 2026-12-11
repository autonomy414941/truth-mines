"""Unit tests (including negative controls) for verify_natural_monotone_ips_barriers."""

from __future__ import annotations

import unittest

from verify_natural_monotone_ips_barriers import (
    run_all_checks,
    verify_berkowitz_slice_dag_and_razborov_approximator,
    verify_functional_ips_sparsity_and_cnf_collapse,
    verify_ggm_hybrid_and_algebraic_hitting,
)


class TestNaturalMonotoneIpsBarriersVerifier(unittest.TestCase):
    def test_positive_verifications(self) -> None:
        report = run_all_checks()
        ggm = report["ggm_and_algebraic_natural"]
        self.assertEqual(ggm["fiber_count_per_truth_table"], 16)
        self.assertEqual(ggm["moment_curve_hitting_size"], 3)

        mono = report["monotone_slice_and_razborov"]
        self.assertGreater(mono["max_monotone_slice_dag_gates"], 0)
        self.assertEqual(mono["dnfs_checked"], 5)

        ips = report["functional_ips_and_cnf"]
        self.assertEqual(ips["max_multilinear_sparsity"], 16)
        self.assertEqual(ips["cnf_clauses_checked"], 9)
        self.assertEqual(ips["boolean_points_checked"], 64)

    def test_negative_controls(self) -> None:
        with self.assertRaises(ValueError):
            verify_ggm_hybrid_and_algebraic_hitting(
                adversarial_under_hybrid_factor=True
            )
        with self.assertRaises(ValueError):
            verify_berkowitz_slice_dag_and_razborov_approximator(
                adversarial_broken_pseudocomplement=True
            )
        with self.assertRaises(ValueError):
            verify_berkowitz_slice_dag_and_razborov_approximator(
                adversarial_allow_width_k=True
            )
        with self.assertRaises(ValueError):
            verify_functional_ips_sparsity_and_cnf_collapse(
                adversarial_satisfiable_cnf=True
            )


if __name__ == "__main__":
    unittest.main()
