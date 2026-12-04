#!/usr/bin/env python3
"""Tests for verify_atom_theorem.py, planted_cut_graphs.py, check_atom_theorem.cpp and
compare_summaries.py."""

from __future__ import annotations

import itertools
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import planted_cut_graphs as pc
import verify_atom_theorem as va


def graph6(n: int, edges: list[tuple[int, int]]) -> str:
    return pc.to_graph6(n, {(min(a, b), max(a, b)) for a, b in edges})


K4 = graph6(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
C6 = graph6(6, [(i, (i + 1) % 6) for i in range(6)])
K33 = graph6(6, [(i, j) for i in range(3) for j in range(3, 6)])
TWO_K4 = graph6(8, [(a, b) for base in (0, 4) for a in range(base, base + 4) for b in range(a + 1, base + 4)])
# Two copies of K4 minus an edge, joined by two edges: the smallest cubic graph with atoms.
DIAMONDS_EDGES = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (0, 4), (1, 5)]
DIAMONDS = graph6(8, DIAMONDS_EDGES)


class GraphToolsTest(unittest.TestCase):
    def test_parses_graph6_into_adjacency_masks(self) -> None:
        n, adj = va.parse_graph6(DIAMONDS)
        self.assertEqual(n, 8)
        self.assertEqual(sorted(va.edges_of(n, adj)), sorted(DIAMONDS_EDGES))

    def test_counts_components_and_boundary_edges(self) -> None:
        n, adj = va.parse_graph6(DIAMONDS)
        self.assertEqual(len(va.components(adj, 0b11111111)), 1)
        self.assertEqual(sorted(va.components(adj, 0b11111100)), [0b00001100, 0b11110000])
        self.assertEqual(va.boundary(adj, 0b00001111), 2)
        self.assertEqual(va.boundary(adj, 0b00000001), 3)

    def test_decides_one_toughness(self) -> None:
        self.assertTrue(va.is_one_tough(*va.parse_graph6(K4)))
        self.assertTrue(va.is_one_tough(*va.parse_graph6(C6)))
        self.assertFalse(va.is_one_tough(*va.parse_graph6(TWO_K4)))

    def test_finds_all_edges_of_a_cycle_critical(self) -> None:
        n, adj = va.parse_graph6(C6)
        self.assertEqual(len(va.critical_edges(n, adj)), 6)


class AtomTheoremTest(unittest.TestCase):
    def test_finds_the_two_atoms_of_the_diamond_graph(self) -> None:
        n, adj = va.parse_graph6(DIAMONDS)
        atoms, small = va.atoms_of(n, adj, 3)
        self.assertEqual(sorted(atom.vertices for atom in atoms), [0b00001111, 0b11110000])
        self.assertTrue(all(atom.boundary_edges == 2 and atom.complement_connected for atom in atoms))
        self.assertEqual(sorted(atom.attachment for atom in atoms), [0b00000011, 0b00110000])
        self.assertGreaterEqual(small, 2)

    def test_finds_the_critical_edges_of_the_diamond_graph(self) -> None:
        n, adj = va.parse_graph6(DIAMONDS)
        # The middle edge of a diamond leaves both attachment vertices aside and is critical,
        # so the hypothesis of Theorem A on the edge is needed.
        self.assertEqual(sorted(va.critical_edges(n, adj)), [(0, 4), (1, 5), (2, 3), (6, 7)])

    def test_checks_the_diamond_graph_with_all_proof_steps(self) -> None:
        report = va.Report()
        va.check_graph(DIAMONDS, report, steps=True)
        self.assertEqual((report.checked, report.atoms, report.atom_edges_covered, report.critical), (1, 2, 8, 4))
        self.assertEqual(report.atoms_by_boundary, {2: 2})
        self.assertEqual(report.step_sets, 2 * 5 * 2 ** 6)

    def test_checks_graphs_without_small_sets(self) -> None:
        report = va.Report()
        for text in (K4, K33):
            va.check_graph(text, report, steps=True)
        self.assertEqual((report.checked, report.without_small_set, report.critical), (2, 2, 0))

    def test_skips_graphs_outside_the_theorem(self) -> None:
        report = va.Report()
        va.check_graph(C6, report, steps=False)
        va.check_graph(TWO_K4, report, steps=False)
        self.assertEqual((report.graphs, report.skipped, report.not_one_tough, report.checked), (2, 1, 1, 0))

    def test_rejects_a_set_that_is_not_an_atom(self) -> None:
        n, adj = va.parse_graph6(K4)
        fake = va.Atom(vertices=0b0011, boundary_edges=4, attachment=0b0011, complement_connected=True)
        with self.assertRaises(va.VerificationFailure):
            va.check_steps(n, adj, 3, fake, 0, 1)

    def test_checks_a_five_regular_graph_with_four_boundary_edges(self) -> None:
        edges = pc.planted(12, 5, [0] * 6 + [1] * 6, 4, random.Random(5), 200, 400000)
        self.assertIsNotNone(edges)
        report = va.Report()
        va.check_graph(pc.to_graph6(12, edges), report, steps=True)
        self.assertEqual(report.checked, 1)
        self.assertEqual(report.atoms_by_boundary, {4: 2})
        self.assertGreater(report.step_sets, 0)

    def test_checks_a_five_regular_graph_with_three_boundary_edges(self) -> None:
        # A block of seven vertices with three leaving edges is an atom unless it contains a
        # smaller small set, so a few seeds are tried.
        boundaries: set[int] = set()
        for seed in range(1, 9):
            edges = pc.planted(14, 5, [0] * 7 + [1] * 7, 3, random.Random(seed), 200, 400000)
            self.assertIsNotNone(edges)
            report = va.Report()
            va.check_graph(pc.to_graph6(14, edges), report, steps=True)
            self.assertEqual(report.checked + report.not_one_tough, 1)
            boundaries |= set(report.atoms_by_boundary)
        self.assertIn(3, boundaries)


def two_block_graph(removed_p: frozenset[tuple[int, int]] = frozenset({(0, 1), (2, 3), (4, 5)}),
                    attached: tuple[int, int] = (4, 5)) -> tuple[int, list[tuple[int, int]], dict[str, int]]:
    """A 6-regular graph on 29 vertices in which the second alternative of Proposition C occurs.

    Each of two blocks is K7 on p0..p6 minus p0p1, p2p3, p4p5, and K7 on b0..b6 minus b0b1,
    joined by p4b0 and p5b1. The two vertices p0 are adjacent, and a vertex z is adjacent to
    p1, p2, p3 of both blocks. The example is due to the GPT referee of the proof.

    With the edges p0p1, p0p2, p3p4 removed instead and the blocks joined by p0b0 and p4b1,
    the two vertices p0 are attachment vertices of the atom.
    """
    name: dict[str, int] = {}
    edges: list[tuple[int, int]] = []
    for side in (0, 1):
        for i in range(7):
            name[f"p{i}_{side}"] = 14 * side + i
            name[f"b{i}_{side}"] = 14 * side + 7 + i
        for i in range(7):
            for j in range(i + 1, 7):
                if (i, j) not in removed_p:
                    edges.append((name[f"p{i}_{side}"], name[f"p{j}_{side}"]))
                if (i, j) != (0, 1):
                    edges.append((name[f"b{i}_{side}"], name[f"b{j}_{side}"]))
        edges.append((name[f"p{attached[0]}_{side}"], name[f"b0_{side}"]))
        edges.append((name[f"p{attached[1]}_{side}"], name[f"b1_{side}"]))
    name["z"] = 28
    edges.append((name["p0_0"], name["p0_1"]))
    for side in (0, 1):
        for i in (1, 2, 3):
            edges.append((name["z"], name[f"p{i}_{side}"]))
    return 29, edges, name


def three_block_graph() -> str:
    """A 5-regular graph on 18 vertices with an atom whose removal leaves two components.

    The atom is K6 on 0..5 minus the edges 0-1 and 0-2. Each of the other two blocks is K6
    minus an edge. The ends of the missing edge of the first block are joined to 1 and 0,
    those of the second block to 0 and 2. The attachment vertices of the atom are 0, 1, 2.
    """
    edges = [(a, b) for a in range(6) for b in range(a + 1, 6) if (a, b) not in {(0, 1), (0, 2)}]
    for base in (6, 12):
        edges += [(a, b) for a in range(base, base + 6) for b in range(a + 1, base + 6) if (a, b) != (base, base + 1)]
    edges += [(6, 1), (7, 0), (12, 0), (13, 2)]
    return graph6(18, edges)


class SecondAlternativeTest(unittest.TestCase):
    def test_shows_a_critical_edge_through_a_set_inside_the_atom(self) -> None:
        n, edges, name = two_block_graph()
        adj = [0] * n
        for a, b in edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        self.assertEqual({va.popcount(mask) for mask in adj}, {6})
        # A Hamilton cycle, so the graph is 1-tough.
        order = ["p1", "p2", "p4", "b0", "b2", "b3", "b4", "b5", "b6", "b1", "p5", "p3", "p6", "p0"]
        cycle = [name["z"]] + [name[f"{v}_0"] for v in order] + [name[f"{v}_1"] for v in reversed(order)]
        self.assertEqual(len(set(cycle)), n)
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            self.assertTrue((adj[a] >> b) & 1)
        atom_vertices = [name[f"p{i}_{side}"] for side in (0, 1) for i in range(7)] + [name["z"]]
        atom = sum(1 << v for v in atom_vertices)
        full = (1 << n) - 1
        self.assertEqual(va.boundary(adj, atom), 4)
        # Every nonempty proper subset of the atom has at least 6 boundary edges.
        smallest = 99
        subset = (atom - 1) & atom
        while subset:
            smallest = min(smallest, va.boundary(adj, subset))
            subset = (subset - 1) & atom
        self.assertEqual(smallest, 6)
        self.assertEqual(len(va.components(adj, full & ~atom)), 2)
        # Deleting the edge between the two vertices p0 and the vertex z leaves two components.
        reduced = va.delete_edge(adj, name["p0_0"], name["p0_1"])
        self.assertEqual(len(va.components(reduced, full & ~(1 << name["z"]))), 2)
        attachment = sum(1 << v for v in atom_vertices if adj[v] & ~atom)
        self.assertEqual(attachment & (1 << name["z"]), 0)
        self.assertEqual(va.popcount(attachment), 4)

    def test_shows_a_critical_edge_between_two_attachment_vertices(self) -> None:
        n, edges, name = two_block_graph(frozenset({(0, 1), (0, 2), (3, 4)}), (0, 4))
        adj = [0] * n
        for a, b in edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        self.assertEqual({va.popcount(mask) for mask in adj}, {6})
        # A Hamilton cycle, so the graph is 1-tough.
        order = ["p1", "p2", "p3", "p5", "p6", "p4", "b1", "b2", "b3", "b4", "b5", "b6", "b0", "p0"]
        cycle = [name["z"]] + [name[f"{v}_0"] for v in order] + [name[f"{v}_1"] for v in reversed(order)]
        self.assertEqual(len(set(cycle)), n)
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            self.assertTrue((adj[a] >> b) & 1)
        atom_vertices = [name[f"p{i}_{side}"] for side in (0, 1) for i in range(7)] + [name["z"]]
        atom = sum(1 << v for v in atom_vertices)
        full = (1 << n) - 1
        self.assertEqual(va.boundary(adj, atom), 4)
        smallest = 99
        subset = (atom - 1) & atom
        while subset:
            smallest = min(smallest, va.boundary(adj, subset))
            subset = (subset - 1) & atom
        self.assertEqual(smallest, 6)
        self.assertEqual(len(va.components(adj, full & ~atom)), 2)
        # Deleting the edge between the two vertices p0 and the vertex z leaves two components.
        reduced = va.delete_edge(adj, name["p0_0"], name["p0_1"])
        self.assertEqual(len(va.components(reduced, full & ~(1 << name["z"]))), 2)
        attachment = {v for v in atom_vertices if adj[v] & ~atom}
        self.assertEqual(attachment, {name["p0_0"], name["p0_1"], name["p4_0"], name["p4_1"]})


class CompareSummariesTest(unittest.TestCase):
    def run_compare(self, lines: list[str]) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as folder:
            paths = []
            for index, line in enumerate(lines):
                path = pathlib.Path(folder) / f"{index}.out"
                path.write_text(line + "\n", encoding="ascii")
                paths.append(str(path))
            return subprocess.run([sys.executable, str(HERE / "compare_summaries.py"), *paths],
                                  capture_output=True, text=True, check=False)

    def test_accepts_outputs_with_equal_counts(self) -> None:
        result = self.run_compare(["graphs=5 checked=5 atoms=2 critical_edges=4 failures=0",
                                   "graphs=5 skipped=0 checked=5 atoms=2 critical_edges=4 failures=0"])
        self.assertEqual(result.returncode, 0)
        self.assertIn("same critical_edges=4 in 2 outputs", result.stdout)

    def test_reports_outputs_with_different_counts(self) -> None:
        result = self.run_compare(["graphs=5 checked=5 atoms=2 critical_edges=4 failures=0",
                                   "graphs=5 checked=5 atoms=2 critical_edges=5 failures=0"])
        self.assertEqual(result.returncode, 1)
        self.assertIn("DIFFERENT critical_edges: 4 5", result.stdout)

    def test_reports_an_output_with_failures(self) -> None:
        result = self.run_compare(["graphs=5 checked=5 failures=1", "graphs=5 checked=5 failures=0"])
        self.assertEqual(result.returncode, 1)


def cut_is_possible(degree: int, sizes: list[int], cut: int) -> bool:
    """Whether the cut edges can be spread over the pairs of blocks so that every block keeps
    an even number of edge ends inside it."""
    pairs = list(itertools.combinations(range(len(sizes)), 2))
    for split in itertools.product(range(cut + 1), repeat=len(pairs)):
        if sum(split) != cut:
            continue
        ends = [0] * len(sizes)
        for (a, b), count in zip(pairs, split):
            ends[a] += count
            ends[b] += count
        if all(degree * size >= end and (degree * size - end) % 2 == 0 for size, end in zip(sizes, ends)):
            return True
    return False


def planted_stages(text: str) -> list[tuple[int, list[int], int]]:
    """Degree, block sizes and cut of every planted stage of a runner script."""
    pattern = re.compile(r"\s*(?:planted|cross_planted|graphs_planted) (\d+) ([\d,]+) (\d+) ")
    return [(int(match[1]), [int(size) for size in match[2].split(",")], int(match[3]))
            for match in map(pattern.match, text.splitlines()) if match]


class PlantedCutTest(unittest.TestCase):
    def test_runner_scripts_list_only_planted_stages_of_possible_parity(self) -> None:
        stages = [stage for script in ("run_checks.sh", "run_side_checks.sh")
                  for stage in planted_stages((HERE / script).read_text())]
        self.assertGreater(len(stages), 15)
        for degree, sizes, cut in stages:
            self.assertTrue(cut_is_possible(degree, sizes, cut), (degree, sizes, cut))

    def test_finds_a_planted_stage_of_impossible_parity(self) -> None:
        stages = planted_stages("    cross_planted 5 6,6 3 200 22\n    planted 5 7,7,6 5 100 6\n")
        self.assertEqual(stages, [(5, [6, 6], 3), (5, [7, 7, 6], 5)])
        self.assertFalse(cut_is_possible(5, [6, 6], 3))
        self.assertTrue(cut_is_possible(5, [7, 7, 6], 5))

    def test_makes_regular_graphs_with_the_requested_cut(self) -> None:
        block = [0] * 7 + [1] * 7
        edges = pc.planted(14, 5, block, 3, random.Random(3), 200, 400000)
        self.assertIsNotNone(edges)
        degree = [0] * 14
        for a, b in edges:
            degree[a] += 1
            degree[b] += 1
        self.assertEqual(set(degree), {5})
        self.assertEqual(sum(1 for a, b in edges if block[a] != block[b]), 3)

    def test_reports_an_unreachable_cut(self) -> None:
        # 5 * 7 - 2 e(X) is odd, so two blocks of seven vertices cannot have four edges between them.
        self.assertIsNone(pc.planted(14, 5, [0] * 7 + [1] * 7, 4, random.Random(3), 50, 20000))


@unittest.skipUnless(shutil.which("g++"), "needs g++")
class CompiledCheckerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.binary = str(pathlib.Path(cls.tmp.name) / "check_atom_theorem")
        subprocess.run(["g++", "-O2", "-o", cls.binary, str(HERE / "check_atom_theorem.cpp")], check=True)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def run_checker(self, graphs: list[str], *args: str) -> tuple[int, dict[str, int]]:
        done = subprocess.run([self.binary, *args], input="\n".join(graphs) + "\n", capture_output=True, text=True)
        summary = next(line for line in done.stdout.splitlines() if line.startswith("graphs="))
        return done.returncode, {key: int(value) for key, value in (item.split("=") for item in summary.split())}

    def test_agrees_with_the_python_checker_on_sample_graphs(self) -> None:
        graphs = [K4, K33, DIAMONDS, C6, TWO_K4]
        status, summary = self.run_checker(graphs, "steps")
        report = va.Report()
        for text in graphs:
            va.check_graph(text, report, steps=False)
        self.assertEqual(status, 0)
        self.assertEqual(summary["failures"], 0)
        self.assertEqual(summary["checked"], report.checked)
        self.assertEqual(summary["critical_edges"], report.critical)
        self.assertEqual(summary["atoms"], report.atoms)
        self.assertEqual(summary["atom_edges_covered"], report.atom_edges_covered)
        self.assertEqual(summary["skipped_not_regular_or_degree_below_3"], report.skipped)
        self.assertEqual(summary["not_one_tough"], report.not_one_tough)

    def test_covers_an_edge_of_an_atom_with_disconnected_complement(self) -> None:
        status, summary = self.run_checker([three_block_graph()], "steps")
        self.assertEqual(status, 0)
        self.assertEqual(summary["checked"], 1)
        self.assertEqual(summary["atoms"], 3)
        self.assertEqual(summary["atoms_connected_complement"], 2)
        self.assertEqual(summary["atom_edges_covered_disconnected_complement"], 1)
        self.assertEqual(summary["failures"], 0)

    def test_finds_no_critical_edge_inside_two_complementary_atoms(self) -> None:
        rng = random.Random(3)
        block = [0] * 7 + [1] * 7
        graphs = []
        while len(graphs) < 4:
            edges = pc.planted(14, 5, block, 3, rng, 400, 400000)
            if edges is not None:
                graphs.append(pc.to_graph6(14, edges))
        status, summary = self.run_checker(graphs)
        self.assertEqual(status, 0)
        self.assertGreaterEqual(summary["atoms_with_atom_complement"], 2)
        self.assertEqual(summary["failures"], 0)

    def test_counts_tight_sets_with_both_attachment_vertices(self) -> None:
        status, summary = self.run_checker([DIAMONDS])
        self.assertEqual(status, 0)
        self.assertEqual(summary["critical_edges_inside_atoms"], 2)
        self.assertEqual(summary["bridges_with_two_attachment_vertices_in_S"], 2)


if __name__ == "__main__":
    unittest.main()
