#!/usr/bin/env python3
"""Unit tests for verify_full_basis_formula_degree.py."""
from __future__ import annotations

from pathlib import Path
import unittest

import verify_full_basis_formula_degree as verifier


class TestVerifyFullBasisFormulaDegree(unittest.TestCase):
    def test_16_gate_classification(self) -> None:
        verifier.verify_16_gate_classification()

    def test_spine_factorization_and_pruning(self) -> None:
        verifier.verify_spine_factorization_and_pruning()

    def test_certificate_and_small_sizes(self) -> None:
        repo_root = Path(__file__).resolve().parents[2]
        verifier.verify_certificate_and_small_sizes(repo_root)

    def test_walsh_depth3_and_correlation(self) -> None:
        verifier.verify_walsh_depth3_and_correlation()


if __name__ == "__main__":
    unittest.main()
