import json
import subprocess
import sys
import unittest
from pathlib import Path

from verify_krajicek_lemma_four_obstructions import (
    run_all_verifications,
    verify_lemma_four_binary_search_tree,
    verify_matched_fiber_and_labeling_universal_error,
    verify_selective_design_and_unprunability,
)


class TestKrajicekLemmaFourObstructionsVerifier(unittest.TestCase):
    def test_all_positive_checks(self) -> None:
        report = run_all_verifications()
        self.assertTrue(report["matched_fiber_and_labeling_error"]["tight_equality_on_dead_hole"])
        self.assertTrue(report["selective_design_and_unprunability"]["unprunable_leaf_lower_bound_verified"])
        tree_rep = report["lemma_four_binary_search_tree"]
        self.assertEqual(tree_rep["verified_primes"], [2, 3])
        self.assertEqual(tree_rep["compressed_depth"], 4)
        self.assertTrue(tree_rep["compressed_leaf_equivalence"])
        self.assertEqual(tree_rep["exact_chi_counts"]["p=2,n=6,m=4"]["both_dead_restrictions"], 42)
        self.assertGreaterEqual(tree_rep["scalar_collapse_restrictions_checked"], 444)

    def test_negative_controls(self) -> None:
        with self.assertRaises(RuntimeError):
            verify_matched_fiber_and_labeling_universal_error(adversarial_drop_conditional_factor=True)
        with self.assertRaises(RuntimeError):
            verify_selective_design_and_unprunability(adversarial_use_symmetric_design_in_char_two=True)
        with self.assertRaises(RuntimeError):
            verify_selective_design_and_unprunability(adversarial_underprune_leaves=True)
        with self.assertRaises(RuntimeError):
            verify_lemma_four_binary_search_tree(adversarial_compressed_drop_v1_shift=True)
        with self.assertRaises(RuntimeError):
            verify_lemma_four_binary_search_tree(adversarial_count_all_paths_surviving=True)
        with self.assertRaises(RuntimeError):
            verify_lemma_four_binary_search_tree(adversarial_inject_second_surviving_path=True)

    def test_cli_json(self) -> None:
        script = Path(__file__).with_name("verify_krajicek_lemma_four_obstructions.py")
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        data = json.loads(proc.stdout)
        self.assertIn("lemma_four_binary_search_tree", data)


if __name__ == "__main__":
    unittest.main()
