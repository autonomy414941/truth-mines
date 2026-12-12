import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_krajicek_php_search_trees as verifier


class TestKrajicekPhpSearchTreesVerifier(unittest.TestCase):
    def test_all_positive_checks(self) -> None:
        report = verifier.run_all_checks()
        self.assertEqual(
            report["restriction_double_counting"]["double_counting_pairs_checked"],
            12 + 20 + 30,
        )
        self.assertEqual(
            report["three_hole_degree_two_design"]["primes_verified"],
            [2, 3, 5, 7],
        )
        self.assertGreater(
            report["three_hole_degree_two_design"]["pc_generators_checked"],
            1500,
        )
        eq2 = report["exact_eq_two_bounds"]
        self.assertEqual(eq2["exact_sparse_n5_chi_ones"], 11)
        self.assertEqual(eq2["exact_sparse_n5_zero_path_chi_ones"], 10)
        self.assertLess(eq2["nonvacuous_sparse_n7_loss"], eq2["nonvacuous_sparse_n7_lhs"])
        self.assertEqual(eq2["nonvacuous_sparse_n7_chi_ones"], 10260)
        self.assertEqual(eq2["read_once_n4_chi_ones"], 113)
        self.assertEqual(eq2["read_once_n4_consistency_only"], 245)
        self.assertEqual(eq2["read_once_chi_ones"], 1980)
        self.assertEqual(eq2["read_once_consistency_only"], 3000)
        self.assertLess(eq2["read_once_chi_ones"], eq2["read_once_consistency_only"])
        self.assertGreater(eq2["span_oracle_calls"], 40000)

    def test_pigeon2_to_hole0_regression(self) -> None:
        # Reviewer regression case on Res(5, 4): rho maps only pigeon 2 to hole 0.
        # Query X_{0,0} * X_{1,1} restricts to 0 * X_{1,1} = 0 even though X_{1,1} is live;
        # on path a_0 = 0 with label (0, 0), 1 is not in Span(W(P_0)^rho) and hole 0 is occupied,
        # so chi(P_0, rho) = 1, while on path a_0 = 1, 1 is in Span(W(P_1)^rho), so chi = 0.
        rho = {2: 0}
        lbl_err0, surv0, chi0 = verifier.evaluate_exact_chi_with_span_oracle(
            5, rho, [[(1, ((0, 0), (1, 1))), (0, ())]], (0, 0), 2, canonical_cache=None
        )
        self.assertTrue(lbl_err0)
        self.assertTrue(surv0)
        self.assertTrue(chi0)

        lbl_err1, surv1, chi1 = verifier.evaluate_exact_chi_with_span_oracle(
            5, rho, [[(1, ((0, 0), (1, 1))), (-1, ())]], (1, 1), 2, canonical_cache=None
        )
        self.assertFalse(lbl_err1)
        self.assertFalse(surv1)
        self.assertFalse(chi1)

    def test_negative_controls(self) -> None:
        # 1 is directly in span of [1, 0, 0]
        self.assertTrue(verifier.one_in_linear_span_mod_p([[1, 0, 0]], 0, 3, 3))
        # 1 is NOT in span of [0, 1, 2]
        self.assertFalse(verifier.one_in_linear_span_mod_p([[0, 1, 2]], 0, 3, 3))
        # m > n yields 0 PHP restrictions
        self.assertEqual(verifier.enumerate_php_restrictions(3, 4), [])

    def test_cli_json(self) -> None:
        script = Path(__file__).resolve().parent / "verify_krajicek_php_search_trees.py"
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn('"three_hole_degree_two_design"', proc.stdout)
        self.assertIn('"span_oracle_calls"', proc.stdout)


if __name__ == "__main__":
    unittest.main()
