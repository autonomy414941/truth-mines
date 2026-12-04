"""Tests for the digraphs D(b, l), their separators and the cycle counting."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bounds_by_degree
import check_implementations_agree
import openly_disjoint_cycles as odc
import two_sided_digraphs as family
import verify_two_sided_digraphs as verifier
import write_lean_certificate

COMPLETE_FOUR = {u: {w for w in range(4) if w != u} for u in range(4)}
DIRECTED_TRIANGLE = {0: {1}, 1: {2}, 2: {0}}
# Two cycles through 0 that share the vertex 3: 0 -> 1 -> 3 -> 0 and 0 -> 2 -> 3 -> 0.
PINCHED = {0: {1, 2}, 1: {3}, 2: {3}, 3: {0}}


class ParametersTest(unittest.TestCase):
    def test_computes_the_derived_numbers_of_the_degree_ten_digraph(self):
        par = family.parameters(1, 4)
        self.assertEqual((par.r, par.k, par.p, par.joints_per_stage), (10, 6, 2, 4))
        self.assertEqual((par.vertices, par.bound), (88, 8))

    def test_rejects_a_pair_whose_degree_is_not_an_integer(self):
        with self.assertRaises(ValueError):
            family.parameters(2, 7)

    def test_rejects_a_chain_shorter_than_3b_minus_1(self):
        with self.assertRaises(ValueError):
            family.parameters(3, 6)

    def test_lists_admissible_pairs_in_order_of_degree(self):
        self.assertEqual(family.admissible(11), [(1, 2), (1, 3), (2, 5), (1, 4), (2, 6)])


class ConstructionTest(unittest.TestCase):
    def test_builds_a_simple_regular_digraph(self):
        for b, l in ((1, 2), (1, 4), (2, 5), (3, 8)):
            par = family.parameters(b, l)
            order = family.vertices(par)
            self.assertEqual(len(order), par.vertices)
            self.assertEqual(odc.degree_defects(order, family.arcs(par), par.r), [])

    def test_gives_every_head_b_arcs_from_its_own_chain(self):
        par = family.parameters(3, 9)
        received = [0] * par.k
        for i in range(1, par.l + 1):
            for h in family.chain_heads(par, i):
                received[h] += 1
        self.assertEqual(received, [par.b] * par.k)

    def test_asks_for_b_times_r_arcs_from_joints_on_each_side(self):
        par = family.parameters(2, 6)
        self.assertEqual(family.offset(par, par.l + 1), par.b * par.r)

    def test_gives_a_separator_for_every_vertex(self):
        par = family.parameters(2, 6)
        out = family.digraph(par)
        for v in family.vertices(par):
            separator = family.separator(par, v)
            self.assertLessEqual(len(separator), par.bound)
            self.assertTrue(odc.meets_every_cycle(out, v, separator))

    def test_reaches_the_bound_in_the_degree_ten_digraph(self):
        par = family.parameters(1, 4)
        self.assertEqual(odc.largest_count(family.digraph(par)), 8)


class CycleCountingTest(unittest.TestCase):
    def test_counts_cycles_of_length_two(self):
        self.assertEqual(odc.cycles_through(COMPLETE_FOUR, 0), 3)

    def test_counts_one_cycle_in_a_directed_triangle(self):
        self.assertEqual(odc.largest_count(DIRECTED_TRIANGLE), 1)

    def test_counts_one_cycle_when_two_cycles_share_a_second_vertex(self):
        self.assertEqual(odc.cycles_through(PINCHED, 0), 1)

    def test_accepts_a_set_that_meets_every_cycle(self):
        self.assertTrue(odc.meets_every_cycle(PINCHED, 0, {3}))

    def test_refuses_a_set_that_misses_a_cycle(self):
        self.assertFalse(odc.meets_every_cycle(PINCHED, 0, {1}))

    def test_refuses_a_set_that_contains_the_vertex_itself(self):
        self.assertFalse(odc.meets_every_cycle(PINCHED, 0, {0, 3}))


class DegreeDefectsTest(unittest.TestCase):
    def test_reports_a_repeated_arc(self):
        self.assertIn("an arc occurs twice", odc.degree_defects([0, 1], [(0, 1), (0, 1), (1, 0)], 1))

    def test_reports_a_loop(self):
        self.assertIn("loop at 0", odc.degree_defects([0], [(0, 0)], 1))

    def test_reports_an_empty_vertex_list(self):
        self.assertTrue(odc.degree_defects([], [], 0))

    def test_reports_a_wrong_degree(self):
        problems = odc.degree_defects([0, 1, 2], [(0, 1), (1, 0)], 1)
        self.assertEqual(problems, ["2 has out-degree 0 and in-degree 0"])


class VerifierTest(unittest.TestCase):
    def test_passes_the_degree_six_digraph(self):
        par, largest, exact, problems = verifier.check(1, 3, exact_up_to=100)
        self.assertEqual((par.r, largest, exact, problems), (6, 5, 5, []))

    def test_reports_a_separator_that_misses_a_cycle(self):
        original = family.separator
        family.separator = lambda par, v: set()
        try:
            problems = verifier.check(1, 2, exact_up_to=0)[3]
        finally:
            family.separator = original
        self.assertTrue(any("misses a cycle" in problem for problem in problems))


class ComparisonTest(unittest.TestCase):
    def test_finds_the_two_implementations_in_agreement(self):
        self.assertEqual(check_implementations_agree.compare(2, 5, exact_up_to=100), [])

    def test_reports_a_difference_between_the_implementations(self):
        original = family.needed
        family.needed = lambda par, i: par.l - i + 1
        try:
            problems = check_implementations_agree.compare(2, 5, exact_up_to=0)
        finally:
            family.needed = original
        self.assertTrue(problems)


class BoundsTest(unittest.TestCase):
    def test_gives_eight_for_degree_ten(self):
        members = [family.parameters(b, l) for b, l in family.admissible(20)]
        self.assertEqual(bounds_by_degree.family_bound(10, members), (8, 1, 4))

    def test_gives_three_for_degree_one(self):
        members = bounds_by_degree.members_up_to(1)
        self.assertEqual(bounds_by_degree.family_bound(1, members), (3, 1, 2))

    def test_gives_nine_as_the_earlier_bound_for_degree_ten(self):
        self.assertEqual(bounds_by_degree.earlier_bound(10), 9)


class LeanCertificateTest(unittest.TestCase):
    def test_writes_one_row_of_four_masks_per_vertex(self):
        text = write_lean_certificate.lean_file(1, 2, "sample")
        self.assertEqual(text.count("⟩"), 16)
        self.assertIn("    ⟨15, 0x", text)
        self.assertIn("n := 16", text)
        self.assertIn("t := 3", text)

    def test_writes_the_out_neighbours_of_every_vertex_as_a_mask(self):
        par, rows = write_lean_certificate.certificate(1, 4)
        order = family.vertices(par)
        out = family.digraph(par)
        for position, v in enumerate(order):
            expected = {n for n, w in enumerate(order) if w in out[v]}
            written = {n for n in range(len(order)) if rows["out"][position] >> n & 1}
            self.assertEqual(written, expected)

    def test_writes_the_separator_of_every_vertex_as_a_mask(self):
        par, rows = write_lean_certificate.certificate(1, 4)
        order = family.vertices(par)
        for position, v in enumerate(order):
            expected = {n for n, w in enumerate(order) if w in family.separator(par, v)}
            written = {n for n in range(len(order)) if rows["sep"][position] >> n & 1}
            self.assertEqual(written, expected)

    def test_reproduces_the_certificate_files_of_the_repository(self):
        folder = pathlib.Path(__file__).resolve().parents[2] / "TruthMines" / "OpenlyDisjointCycles"
        for b, l, name in ((1, 4, "witness10"), (3, 12, "witness27")):
            committed = (folder / f"{name[0].upper()}{name[1:]}.lean").read_text(encoding="utf-8")
            self.assertEqual(write_lean_certificate.lean_file(b, l, name), committed)

    def test_closed_set_contains_the_vertex_and_avoids_the_separator(self):
        par = family.parameters(1, 2)
        out = family.digraph(par)
        v = family.vertices(par)[0]
        separator = family.separator(par, v)
        closed = write_lean_certificate.closed_set(out, v, separator)
        self.assertIn(v, closed)
        self.assertFalse(closed & separator)
        for u in closed:
            self.assertTrue(out[u] <= closed | separator)


if __name__ == "__main__":
    unittest.main()
