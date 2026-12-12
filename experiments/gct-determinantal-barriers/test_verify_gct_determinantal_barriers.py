import json
import subprocess
import sys
import unittest
from pathlib import Path

from verify_gct_determinantal_barriers import (
    check_kernel_degree_bound,
    det_int,
    is_linear_form_matrix_three,
    nonfree_cokernel_three_by_three_cubic,
    run_all_checks,
)


class TestGctDeterminantalBarriersVerifier(unittest.TestCase):
    def test_all_positive_checks(self) -> None:
        report = run_all_checks()
        self.assertEqual(report["two_path_abp_sharpness"]["degrees_verified"], [2, 3, 4, 5])
        self.assertEqual(report["odd_skew_border_and_padded"]["padded_ks_verified"], [0, 1, 2])
        self.assertEqual(report["border_invariant_vanishing"]["q30_nonzero_cubic_monomials"], 6)

    def test_negative_controls(self) -> None:
        # 1. Dropping free rank-1 cokernel allows Sheshadri's 3x3 affine representation of a
        #    homogeneous cubic (m = 3 < 2*3 - 1 = 5):
        mat, expected = nonfree_cokernel_three_by_three_cubic(2, 3, 5, 7, 11, 13)
        self.assertEqual(det_int(mat), expected)
        self.assertFalse(check_kernel_degree_bound(3, 1, 3))
        # 2. Claiming size 2d - 2 suffices under free rank-1 cokernel at d = 4 fails:
        self.assertFalse(check_kernel_degree_bound(6, 1, 4))
        # 3. Dropping entry-degree factor e (claiming m + 1 >= 2d when e = 2, m = 2, d = 3) fails,
        #    while true bound (m + 1) * e >= 2d holds:
        self.assertFalse(check_kernel_degree_bound(2, 1, 3))
        self.assertTrue(check_kernel_degree_bound(2, 2, 3))
        # 4. Inhomogeneous diag(x0, 1, 1) has degree-0 constant entries and is rejected by
        #    is_linear_form_matrix_three:
        inhom_diag = [
            [{(1, 0): 1}, {}, {}],
            [{}, {(0, 0): 1}, {}],
            [{}, {}, {(0, 0): 1}],
        ]
        self.assertFalse(is_linear_form_matrix_three(inhom_diag, 2))

    def test_cli_json(self) -> None:
        script = Path(__file__).with_name("verify_gct_determinantal_barriers.py")
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertIn("odd_skew_border_and_padded", payload)


if __name__ == "__main__":
    unittest.main()
