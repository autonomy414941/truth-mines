import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify as V  # noqa: E402


def f374225():
    return V.parse_facets((HERE / "sources/f374225-facets.txt").read_text(), name="F 374225")


def realization():
    return V.integer_points(HERE / "certificates/f374225-realization.json")


def simplex_boundary(offset=0):
    return [tuple(sorted(offset + u for u in F)) for F in [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4),
                                                           (1, 2, 3, 4)]]


class VerifyTest(unittest.TestCase):
    def test_verify_passes_on_the_shipped_files(self):
        run = subprocess.run([sys.executable, "-E", "-B", "-O", str(HERE / "verify.py")], capture_output=True,
                             text=True, timeout=600)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.rstrip().endswith("all checks passed"))

    def test_realization_check_counts_every_vertex_outside_every_facet(self):
        self.assertEqual(V.check_realization(f374225(), realization()), 54 * 8)

    def test_realization_check_rejects_a_point_moved_inside(self):
        points = realization()
        points[0] = [Fraction(sum(p[i] for p in points), len(points)) for i in range(4)]
        with self.assertRaises(V.CheckFailed):
            V.check_realization(f374225(), points)

    def test_realization_check_rejects_an_affinely_dependent_facet(self):
        points = realization()
        a, b, c, d = f374225()[0]
        points[a] = [Fraction(x + y, 2) for x, y in zip(points[b], points[c])]
        with self.assertRaisesRegex(V.CheckFailed, "affinely dependent"):
            V.check_realization(f374225(), points)

    def test_combinatorics_rejects_a_ridge_in_one_facet(self):
        with self.assertRaisesRegex(V.CheckFailed, "exactly two facets"):
            V.sphere_combinatorics(f374225()[1:])

    def test_combinatorics_rejects_a_disconnected_facet_graph(self):
        with self.assertRaisesRegex(V.CheckFailed, "not connected"):
            V.sphere_combinatorics(simplex_boundary() + simplex_boundary(5))

    def test_combinatorics_counts_f374225(self):
        self.assertEqual(V.sphere_combinatorics(f374225()),
                         {"vertices": 12, "edges": 66, "ridges": 108, "facets": 54})

    def test_parse_facets_rejects_a_repeated_facet(self):
        with self.assertRaisesRegex(V.CheckFailed, "listed twice"):
            V.parse_facets("[0 1 2 3] [3 2 1 0]")

    def test_source_text_rejects_a_changed_file(self):
        data = (HERE / "sources/f374225-facets.txt").read_bytes().replace(b"[0 1 4 8]", b"[0 1 4 9]")
        with self.assertRaisesRegex(V.CheckFailed, "SHA-256"):
            V.source_text("sources/f374225-facets.txt", data=data)

    def test_hull_facets_of_a_simplex_are_its_five_tetrahedra(self):
        points = [[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
        self.assertEqual(V.hull_facets(points), simplex_boundary())

    def test_hull_facets_skip_a_point_inside(self):
        points = [[0, 0, 0, 0], [8, 0, 0, 0], [0, 8, 0, 0], [0, 0, 8, 0], [0, 0, 0, 8], [1, 1, 1, 1]]
        self.assertEqual(V.hull_facets(points), simplex_boundary())

    def test_integer_points_rejects_a_fraction(self):
        path = Path(self.enterContext(tempfile.TemporaryDirectory())) / "points.json"
        path.write_text('{"points": [[1, 2, 3, 4.5]]}')
        with self.assertRaisesRegex(V.CheckFailed, "not an integer"):
            V.integer_points(path)

    def test_parse_facets_reads_the_named_form_and_rejects_a_malformed_entry(self):
        self.assertEqual(V.parse_facets("F 1 = {[0 1 2 3]\n[0 1 2 4]}", name="F 1"), [(0, 1, 2, 3), (0, 1, 2, 4)])
        with self.assertRaisesRegex(V.CheckFailed, "malformed"):
            V.parse_facets("F 1 = {[0 1 2 3] [0 1, 2 4]}", name="F 1")

    def test_parse_facets_rejects_another_heading(self):
        with self.assertRaisesRegex(V.CheckFailed, "not headed"):
            V.parse_facets("T 9 = {[0 1 2 3]}", name="F 1")

    def test_source_realizations_reject_a_repeated_label(self):
        with self.assertRaisesRegex(V.CheckFailed, "twice"):
            V.parse_labelled_realizations("r1:  [[1, 0, 0, 0]]\nr1:  [[0, 1, 0, 0]]")

    def test_integer_points_rejects_a_repeated_key(self):
        path = Path(self.enterContext(tempfile.TemporaryDirectory())) / "points.json"
        path.write_text('{"points": [[1, 2, 3, 4]], "points": [[5, 6, 7, 8]]}')
        with self.assertRaisesRegex(V.CheckFailed, "repeats a key"):
            V.integer_points(path)

    def test_isomorphic_accepts_a_relabelling_and_rejects_another_sphere(self):
        lutz = V.parse_lutz_entries((HERE / "sources/lutz10-current-entries.txt").read_text())
        A = lutz[210033]
        perm = [3, 7, 1, 0, 9, 2, 8, 5, 4, 6]
        self.assertTrue(V.isomorphic(A, sorted(tuple(sorted(perm[v] for v in F)) for F in A)))
        self.assertTrue(V.isomorphic(A, [tuple(reversed([perm[v] + 1 for v in F])) for F in A]))
        self.assertEqual(len(A), len(lutz[210071]))
        self.assertFalse(V.isomorphic(A, lutz[210071]))

    def test_lutz_entries_reject_a_number_split_by_a_line_break(self):
        self.assertEqual(V.parse_lutz_entries("manifold_3_10_1=[[1,2,3,\n10]]"), {1: [(0, 1, 2, 9)]})
        with self.assertRaisesRegex(V.CheckFailed, "malformed"):
            V.parse_lutz_entries("manifold_3_10_1=[[1,2,3,1\n0]]")

    def test_source_realizations_are_parsed_with_labels(self):
        found = V.parse_labelled_realizations("r12:  [[1/2, 0, -3, 4], [0, 1, 0, 0]]")
        self.assertEqual(found, {12: [[Fraction(1, 2), 0, -3, 4], [0, 1, 0, 0]]})


if __name__ == "__main__":
    unittest.main()
