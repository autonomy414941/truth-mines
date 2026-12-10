import json
import subprocess
import sys
import unittest
from pathlib import Path

from verify_pseudo_solution_and_magnification import (
    check_polar_pointwise_bound,
    check_rank_defect_bound_holds,
    exists_linear_parity_oracle_circuit,
    run_all_checks,
)


class TestPseudoSolutionAndMagnificationVerifier(unittest.TestCase):
    def test_all_positive_checks(self) -> None:
        report = run_all_checks()
        self.assertEqual(report["pseudo_solution_rank_defect"]["primes_verified"], [2, 3, 5])
        self.assertEqual(report["quadratic_polar_dispersion"]["quadratic_instances_checked"], 9)
        self.assertEqual(report["magnification_locality"]["oracle_gates"], 4)

    def test_negative_controls(self) -> None:
        # 1. Dropping rank-defect delta=2 to delta=0 on depth-3 repeatedQueryTree fails for every p:
        self.assertFalse(check_rank_defect_bound_holds(27, 3, 3, 3, 27, 0))
        # 2. Overstating polar rank (claiming rank 2 on constant Q(x)=0 at p=2, |V|=8, fiber=8) fails:
        self.assertFalse(check_polar_pointwise_bound(2, 8, 8, 2))
        # 3. Dropping sparsity 2*|L| <= 2^k completely (k=0 fan-in-0 oracle on non-constant L) fails:
        self.assertFalse(exists_linear_parity_oracle_circuit(2, 0, 3, {(0, 1)}))

    def test_cli_json(self) -> None:
        script = Path(__file__).with_name("verify_pseudo_solution_and_magnification.py")
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertIn("magnification_locality", payload)


if __name__ == "__main__":
    unittest.main()
