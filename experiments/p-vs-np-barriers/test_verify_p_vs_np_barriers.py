import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_p_vs_np_barriers as verifier


class TestPvsNPBarriersVerifier(unittest.TestCase):
    def test_all_positive_checks(self) -> None:
        report = verifier.run_all_checks()
        self.assertEqual(report["char_two_collapse"]["gf2_matrices_checked"], 2 + 16 + 512)
        self.assertEqual(report["bipartite_equality"]["verified_identity_dimensions"], [2, 4, 8, 16])
        self.assertEqual(report["multilinear_coset"]["boolean_functions_checked"], 256)
        self.assertEqual(report["yannakakis_fooling"]["square_fooling_set_size"], 4)
        self.assertEqual(report["pseudo_solution_rank_defect"]["primes_verified"], [2, 3, 5])
        self.assertEqual(report["pseudo_solution_rank_defect"]["fiber_outcomes_checked"], 8 + 27 + 125)

    def test_negative_controls(self) -> None:
        all_ones = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]
        self.assertFalse(verifier.is_fooling_set(all_ones, [0, 1], [0, 1]))
        zero_diag = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
        self.assertFalse(verifier.is_fooling_set(zero_diag, [0, 1], [0, 1]))
        self.assertEqual(verifier.rank_mod_prime([(1, 2), (2, 1)], 3), 1)
        self.assertEqual(verifier.rank_mod_prime([(1, 2), (2, 1)], 5), 2)

    def test_cli_json(self) -> None:
        script = Path(__file__).resolve().parent / "verify_p_vs_np_barriers.py"
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn('"primes_verified"', proc.stdout)


if __name__ == "__main__":
    unittest.main()
