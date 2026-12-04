#!/usr/bin/env python3
"""Tests for summarize_checks.py."""

from __future__ import annotations

import contextlib
import io
import pathlib
import tempfile
import unittest

import summarize_checks

CHECKER_KEYS = ("graphs skipped_not_regular_or_degree_below_3 not_one_tough checked without_small_set "
                "with_atoms atoms atoms_connected_complement atom_edges_covered "
                "atom_edges_covered_disconnected_complement critical_edges critical_edges_inside_atoms "
                "bridges_with_two_attachment_vertices_in_S bridges_with_S_inside_atom local_tests "
                "atoms_with_atom_complement graphs_with_all_edges_critical min_noncritical_edges "
                "max_critical_edges step_triples failures").split()


def checker_output(**values: int) -> str:
    row = {key: 0 for key in CHECKER_KEYS}
    row.update(values)
    return (" ".join(f"{key}={value}" for key, value in row.items())
            + "\natoms boundary_edges=2 count=2 all_internal_edges_critical=0\n")


class SummarizeChecksTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.out = pathlib.Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_summary(self) -> tuple[int, str]:
        text = io.StringIO()
        with contextlib.redirect_stdout(text):
            status = summarize_checks.main(self.out)
        return status, text.getvalue()

    def test_prints_one_row_per_checker_stage_and_the_totals(self) -> None:
        (self.out / "status.txt").write_text("regular-d3-n8-steps generator=0 checker=0\n")
        (self.out / "regular-d3-n8-steps.out").write_text(
            checker_output(graphs=5, checked=5, atoms=2, atoms_connected_complement=2, atom_edges_covered=8,
                           critical_edges=4, critical_edges_inside_atoms=2, max_critical_edges=4))
        status, text = self.run_summary()
        self.assertEqual(status, 0)
        self.assertIn("| `regular-d3-n8-steps` | 5 | 5 | 2 | 0 | 8 | 0 | 4 | 2 | 4 | 0 | 0 |", text)
        self.assertIn("totals: graphs=5 checked=5 atoms=2 atom_edges_covered=8", text)
        self.assertIn("degree 3: 2 boundary edges: 2 atoms, 0 with all inside edges critical", text)

    def test_prints_the_counts_of_a_cross_stage(self) -> None:
        (self.out / "status.txt").write_text(
            "cross-regular-d3-n8 generator=0 cpp=0 python=0 independent=0 compare=0\n")
        (self.out / "cross-regular-d3-n8.compare.out").write_text("same checked=5 in 3 outputs\n")
        (self.out / "cross-regular-d3-n8.independent.out").write_text(
            "graphs=5 skipped=0 not_one_tough=0 checked=5 without_small_set=3 atoms=2 atom_edges_covered=8 "
            "critical_edges=4 critical_edges_inside_atoms=2 atoms_with_atom_complement=2 failures=0\n")
        status, text = self.run_summary()
        self.assertEqual(status, 0)
        self.assertIn("| `cross-regular-d3-n8` | 5 | 2 | 8 | 4 | 2 | 2 |", text)

    def test_exits_with_status_one_for_a_failed_stage_or_a_reported_failure(self) -> None:
        (self.out / "status.txt").write_text("regular-d3-n8 generator=0 checker=1\n")
        (self.out / "regular-d3-n8.out").write_text(checker_output(graphs=5, failures=1))
        status, text = self.run_summary()
        self.assertEqual(status, 1)
        self.assertIn("NONZERO STATUS regular-d3-n8", text)
        self.assertIn("FAILURES regular-d3-n8", text)


if __name__ == "__main__":
    unittest.main()
