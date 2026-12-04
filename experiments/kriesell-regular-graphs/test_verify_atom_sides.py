#!/usr/bin/env python3
"""Tests for the side test of Proposition G: verify_atom_sides.py, check_atom_sides.cpp and
independent_side_check.py."""

from __future__ import annotations

import contextlib
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest

import planted_cut_graphs as pc
import verify_atom_sides as vs
import verify_atom_theorem as va

HERE = pathlib.Path(__file__).resolve().parent


def graph6(n: int, edges: list[tuple[int, int]]) -> str:
    return pc.to_graph6(n, {(min(a, b), max(a, b)) for a, b in edges})


def complete_without(n: int, missing: list[tuple[int, int]]) -> str:
    return graph6(n, [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in missing])


# Sides for the degree 5 with four ports.
K6_MINUS_MATCHING = complete_without(6, [(0, 1), (2, 3)])
K6_MINUS_PATH = complete_without(6, [(0, 1), (1, 2)])
# Side for the degree 3 with two ports.
DIAMOND = complete_without(4, [(0, 1)])
TRIANGLE = graph6(3, [(0, 1), (0, 2), (1, 2)])
# Two copies of K6 minus an edge joined by one edge: two ports, but each copy has boundary 2.
TWO_BLOCKS = graph6(12, [(a, b) for base in (0, 6) for a in range(base, base + 6)
                         for b in range(a + 1, base + 6) if (a, b) != (base, base + 1)] + [(0, 6)])
DIAMONDS = graph6(8, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
                      (0, 4), (1, 5)])
C5 = graph6(5, [(i, (i + 1) % 5) for i in range(5)])
SIDES = [K6_MINUS_MATCHING, K6_MINUS_PATH, TRIANGLE, TWO_BLOCKS]


def output_of(function, text: str, *args) -> tuple[int, list[str]]:
    stdin, sys.stdin = sys.stdin, io.StringIO(text)
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            status = function(*args)
    finally:
        sys.stdin = stdin
    return status, out.getvalue().splitlines()


def counts(line: str) -> dict[str, int]:
    return {key: int(value) for key, value in (item.split("=") for item in line.split())}


class PatternTest(unittest.TestCase):
    def test_lists_all_patterns_on_three_ports(self) -> None:
        patterns = vs.all_patterns(3)
        self.assertEqual(len(patterns), 15)
        self.assertEqual(len(set(patterns)), 15)
        self.assertIn((0, 0, 0), patterns)
        self.assertIn((1, 2, 3), patterns)

    def test_counts_the_components_joined_through_common_ports(self) -> None:
        self.assertEqual(vs.join((1, 1, 2), (1, 2, 2)), 1)
        self.assertEqual(vs.join((1, 0, 2), (0, 1, 1)), 2)
        self.assertEqual(vs.join((0, 0, 0), (1, 2, 3)), 3)
        self.assertEqual(vs.join((1, 2, 3), (1, 2, 3)), 3)

    def test_gives_pattern_and_value_of_a_vertex_set(self) -> None:
        n, adj = va.parse_graph6(K6_MINUS_MATCHING)
        full = (1 << n) - 1
        ports = vs.ports_of(n, adj, 5)
        self.assertEqual(ports, [0, 1, 2, 3])
        removed = 0b001111
        pattern, value = vs.pattern_and_value(va.components(adj, full & ~removed), removed, ports)
        self.assertEqual((pattern, value), ((0, 0, 0, 0), 1 - 4))
        removed = 0b110000
        pattern, value = vs.pattern_and_value(va.components(adj, full & ~removed), removed, ports)
        self.assertEqual((pattern, value), ((1, 1, 1, 1), 0 - 2))


class SideTest(unittest.TestCase):
    def test_passes_only_the_edge_between_the_two_vertices_without_ports(self) -> None:
        results = vs.side_test(*va.parse_graph6(K6_MINUS_MATCHING), 5)
        self.assertEqual(len(results), 13)
        self.assertEqual([edge for edge, ok in results.items() if ok], [(4, 5)])

    def test_passes_no_edge_when_one_vertex_carries_two_of_four_ports(self) -> None:
        results = vs.side_test(*va.parse_graph6(K6_MINUS_PATH), 5)
        self.assertEqual(len(results), 13)
        self.assertFalse(any(results.values()))

    def test_passes_the_middle_edge_of_a_diamond_for_degree_three(self) -> None:
        results = vs.side_test(*va.parse_graph6(DIAMOND), 3)
        self.assertEqual([edge for edge, ok in results.items() if ok], [(2, 3)])

    def test_reports_no_atom_side_for_too_many_ports_or_a_small_subset(self) -> None:
        self.assertIsNone(vs.side_test(*va.parse_graph6(TRIANGLE), 5))
        self.assertIsNone(vs.side_test(*va.parse_graph6(TWO_BLOCKS), 5))
        self.assertIsNone(vs.side_test(*va.parse_graph6(K6_MINUS_MATCHING), 4))

    def test_lists_the_passing_edges_of_every_atom_side(self) -> None:
        status, lines = output_of(vs.run_sides, "\n".join(SIDES) + "\n", 5, True)
        self.assertEqual(status, 0)
        self.assertEqual(lines, [
            f"{K6_MINUS_MATCHING} ports=4 edges=13 passing=1 4-5",
            f"{K6_MINUS_PATH} ports=4 edges=13 passing=0",
            "sides=4 atoms=2 all_edges_pass=0 edges=26 edges_passing=1",
        ])


    def test_reports_a_side_all_of_whose_edges_pass(self) -> None:
        original = vs.passing_edges
        vs.passing_edges = lambda n, adj, ports, edges=None: {edge: True for edge in va.edges_of(n, adj)}
        try:
            status, lines = output_of(vs.run_sides, K6_MINUS_MATCHING + "\n", 5, False)
        finally:
            vs.passing_edges = original
        self.assertEqual(status, 0)
        self.assertEqual(lines, [f"PASS {K6_MINUS_MATCHING}",
                                 "sides=1 atoms=1 all_edges_pass=1 edges=13 edges_passing=13"])


class PropositionGTest(unittest.TestCase):
    def test_passes_the_critical_edges_inside_the_atoms_of_a_cubic_graph(self) -> None:
        status, lines = output_of(vs.run_graphs, DIAMONDS + "\n")
        self.assertEqual(status, 0)
        summary = counts(lines[-1])
        self.assertEqual(summary["atoms"], 2)
        self.assertEqual(summary["inside_edges"], 10)
        self.assertEqual(summary["critical_edges_inside_atoms"], 2)
        self.assertEqual(summary["failures"], 0)

    def test_passes_the_critical_edges_inside_every_vertex_set_of_a_cycle(self) -> None:
        status, lines = output_of(vs.run_cuts, C5 + "\n", 4)
        self.assertEqual(status, 0)
        summary = counts(lines[-1])
        self.assertEqual(summary["checked"], 1)
        self.assertGreater(summary["critical_edges_inside_cuts"], 0)
        self.assertEqual(summary["failures"], 0)

    def test_reports_a_critical_edge_that_does_not_pass(self) -> None:
        original = vs.passing_edges
        vs.passing_edges = lambda n, adj, ports, edges=None: {edge: False for edge in edges}
        try:
            status, lines = output_of(vs.run_cuts, C5 + "\n", 4)
        finally:
            vs.passing_edges = original
        self.assertEqual(status, 1)
        self.assertTrue(lines[0].startswith("FAIL"))
        self.assertGreater(counts(lines[-1])["failures"], 0)


class OtherImplementationsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.binary = str(pathlib.Path(cls.tmp.name) / "check_atom_sides")
        subprocess.run(["g++", "-O2", "-o", cls.binary, str(HERE / "check_atom_sides.cpp")], check=True)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def run_program(self, command: list[str], sides: list[str]) -> list[str]:
        done = subprocess.run(command, input="\n".join(sides) + "\n", capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        return done.stdout.splitlines()

    def test_compiled_checker_lists_the_same_passing_edges(self) -> None:
        for degree, sides in ((5, SIDES), (3, [DIAMOND, TRIANGLE])):
            _, expected = output_of(vs.run_sides, "\n".join(sides) + "\n", degree, True)
            self.assertEqual(self.run_program([self.binary, str(degree), "list"], sides), expected)

    def test_independent_checker_lists_the_same_passing_edges(self) -> None:
        program = [sys.executable, str(HERE / "independent_side_check.py")]
        for degree, sides in ((5, SIDES), (3, [DIAMOND, TRIANGLE])):
            _, expected = output_of(vs.run_sides, "\n".join(sides) + "\n", degree, True)
            self.assertEqual(self.run_program([*program, str(degree), "list"], sides), expected)

    def test_compiled_checker_refuses_a_degree_above_eight(self) -> None:
        done = subprocess.run([self.binary, "9"], input=K6_MINUS_MATCHING + "\n", capture_output=True, text=True)
        self.assertEqual(done.returncode, 2)
        self.assertIn("R must be between 1 and 8", done.stderr)

    def test_compiled_checker_stops_at_the_first_edge_that_does_not_pass(self) -> None:
        lines = self.run_program([self.binary, "5", "first"], SIDES)
        self.assertEqual(lines, ["sides=4 atoms=2 all_edges_pass=0"])

    def test_compiled_checker_prints_only_the_summary_when_no_side_passes(self) -> None:
        lines = self.run_program([self.binary, "5"], SIDES)
        self.assertEqual(lines, ["sides=4 atoms=2 all_edges_pass=0 edges=26 edges_passing=1"])


if __name__ == "__main__":
    unittest.main()
