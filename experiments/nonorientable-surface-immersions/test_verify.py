import itertools
import json
import lzma
import random
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify as V  # noqa: E402

# Lutz's 6-vertex projective plane and Csaszar's 7-vertex torus.
PROJECTIVE_PLANE = ((0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5), (1, 2, 5), (1, 3, 4), (1, 4, 5),
                    (2, 3, 4), (2, 3, 5))
TORUS = tuple(sorted(tuple(sorted(((i + a) % 7, (i + b) % 7, (i + c) % 7))) for i in range(7)
                     for a, b, c in ((0, 1, 3), (0, 2, 3))))


def laplace(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1) ** j * m[0][j] * laplace([row[:j] + row[j + 1:] for row in m[1:]]) for j in range(len(m)))


def random_points(rng, n, size=50):
    while True:
        pts = [tuple(rng.randint(-size, size) for _ in range(3)) for _ in range(n)]
        if all(V.det4([(1,) + pts[x] for x in q]) != 0 for q in itertools.combinations(range(n), 4)):
            return pts


def signs(points):
    n = len(points)
    return {q: V.det4([(1,) + tuple(points[x]) for x in q]) > 0 for q in itertools.combinations(range(n), 4)}


def satisfied(clauses, chi, n):
    value = {k + 1: chi[q] for k, q in enumerate(itertools.combinations(range(n), 4))}
    return all(any(value[abs(x)] == (x > 0) for x in c) for c in clauses)


def segment_meets_triangle(p, q, x, y, z):
    """Exact test with fractions: is there a point of the segment pq in the triangle xyz?"""
    cols = [[Fraction(p[i] - q[i]) for i in range(3)], [Fraction(z[i] - x[i]) for i in range(3)],
            [Fraction(z[i] - y[i]) for i in range(3)]]
    rhs = [Fraction(z[i] - q[i]) for i in range(3)]
    m = [[cols[j][i] for j in range(3)] for i in range(3)]
    d = laplace(m)
    if d == 0:
        return False
    sol = []
    for j in range(3):
        mj = [row[:] for row in m]
        for i in range(3):
            mj[i][j] = rhs[i]
        sol.append(laplace(mj) / d)
    alpha, beta, gamma = sol
    return 0 <= alpha <= 1 and beta >= 0 and gamma >= 0 and beta + gamma <= 1


class GeometryTest(unittest.TestCase):
    def test_det4_matches_the_laplace_expansion(self):
        rng = random.Random(1)
        for _ in range(300):
            m = [[rng.randint(-5, 5) for _ in range(4)] for _ in range(4)]
            self.assertEqual(V.det4(m), laplace(m))

    def test_signed_minors_give_the_affine_dependency_of_five_points(self):
        rng = random.Random(2)
        for _ in range(100):
            h = [(1,) + p for p in random_points(rng, 5)]
            lam = [(-1) ** i * V.det4(h[:i] + h[i + 1:]) for i in range(5)]
            self.assertEqual([sum(lam[i] * h[i][j] for i in range(5)) for j in range(4)], [0, 0, 0, 0])

    def test_three_term_grassmann_pluecker_relation_holds(self):
        rng = random.Random(3)
        for _ in range(100):
            e, f, a, b, c, d = ([rng.randint(-9, 9) for _ in range(4)] for _ in range(6))
            br = lambda *rows: V.det4(list(rows))  # noqa: E731
            self.assertEqual(br(e, f, a, b) * br(e, f, c, d) - br(e, f, a, c) * br(e, f, b, d)
                             + br(e, f, a, d) * br(e, f, b, c), 0)

    def test_radon_signs_decide_whether_a_segment_meets_a_triangle(self):
        rng = random.Random(4)
        hits = 0
        for _ in range(400):
            pts = random_points(rng, 5, size=6)
            five = tuple(range(5))
            chi = signs(pts)
            circuit = [(-1) ** i * (1 if chi[five[:i] + five[i + 1:]] else -1) for i in range(5)]
            for edge in itertools.combinations(five, 2):
                rest = [x for x in five if x not in edge]
                radon = len({circuit[x] for x in edge}) == 1 and {circuit[x] for x in rest} == {-circuit[edge[0]]}
                meets = segment_meets_triangle(*(pts[x] for x in edge), *(pts[x] for x in rest))
                self.assertEqual(radon, meets)
                hits += meets
        self.assertGreater(hits, 50)


class SurfaceTest(unittest.TestCase):
    def test_projective_plane_is_a_non_orientable_closed_surface(self):
        self.assertIsNone(V.surface_problem(PROJECTIVE_PLANE))
        self.assertEqual(V.euler_characteristic(PROJECTIVE_PLANE), 1)
        self.assertFalse(V.is_orientable(PROJECTIVE_PLANE))

    def test_torus_is_an_orientable_closed_surface(self):
        self.assertIsNone(V.surface_problem(TORUS))
        self.assertEqual(V.euler_characteristic(TORUS), 0)
        self.assertTrue(V.is_orientable(TORUS))

    def test_surface_check_rejects_a_missing_triangle(self):
        self.assertIsNotNone(V.surface_problem(TORUS[1:]))

    def test_canonical_form_ignores_relabeling(self):
        rng = random.Random(5)
        lutz = V.parse_lutz((HERE / "sources/manifolds_lex_d2_n9_o0_g4.txt").read_text())
        for triangles in lutz[:5]:
            perm = list(range(9))
            rng.shuffle(perm)
            self.assertEqual(V.canonical_form(V.relabel(triangles, dict(enumerate(perm)))), V.canonical_form(triangles))

    def test_canonical_form_separates_lutz_entries(self):
        lutz = V.parse_lutz((HERE / "sources/manifolds_lex_d2_n9_o0_g4.txt").read_text())
        self.assertEqual(len({V.canonical_form(t) for t in lutz}), 37)

    def test_missing_graph_automorphism_groups_have_the_expected_orders(self):
        orders = {name: len(V.missing_graph_automorphisms(9, m)) for name, m in V.MISSING_EDGE_GRAPHS.items()}
        self.assertEqual(sorted(orders.values()), [96, 240, 288, 720, 4320])


class CnfTest(unittest.TestCase):
    def test_signs_of_points_satisfy_the_cnf_exactly_when_they_give_an_immersion(self):
        rng = random.Random(6)
        data = json.loads((HERE / "certificates/ten-vertex-immersion.json").read_text())
        triangles = tuple(sorted(tuple(sorted(t)) for t in data["triangles"]))
        _, clauses = V.immersion_cnf(triangles)
        configurations = [[tuple(p) for p in data["points"]]] + [random_points(rng, 10) for _ in range(30)]
        immersions = 0
        for pts in configurations:
            if not signs(pts)[(0, 1, 2, 3)]:
                pts = [(-x, y, z) for x, y, z in pts]
            ok = V.immersion_problem(triangles, pts) is None
            self.assertEqual(satisfied(clauses, signs(pts), 10), ok)
            immersions += ok
        self.assertGreaterEqual(immersions, 1)

    def test_immersion_check_rejects_a_vertex_moved_across_a_star(self):
        data = json.loads((HERE / "certificates/ten-vertex-immersion.json").read_text())
        triangles = tuple(sorted(tuple(sorted(t)) for t in data["triangles"]))
        points = [tuple(p) for p in data["points"]]
        self.assertIsNone(V.immersion_problem(triangles, points))
        rng = random.Random(7)
        rejected = 0
        for _ in range(50):
            moved = list(points)
            v = rng.randrange(10)
            moved[v] = tuple(rng.randint(-10 ** 6, 10 ** 6) for _ in range(3))
            rejected += V.immersion_problem(triangles, moved) is not None
        self.assertGreater(rejected, 0)


class LratTest(unittest.TestCase):
    # (x1 or x2), (x1 or -x2), (-x1 or x2), (-x1 or -x2)
    CLAUSES = [[1, 2], [1, -2], [-1, 2], [-1, -2]]

    def run_proof(self, lines):
        checker = V.LratChecker(self.CLAUSES)
        for line in lines:
            problem = checker.step(line)
            if problem:
                return problem
        return None if checker.refuted else "no empty clause"

    def test_accepts_a_rup_refutation(self):
        self.assertIsNone(self.run_proof(["5 1 0 1 2 0", "6 0 5 3 4 0"]))

    def test_rejects_a_hint_that_is_not_unit(self):
        self.assertIsNotNone(self.run_proof(["5 1 0 3 0", "6 0 5 3 4 0"]))

    def test_rejects_a_missing_empty_clause(self):
        self.assertEqual(self.run_proof(["5 1 0 1 2 0"]), "no empty clause")

    def test_rejects_a_rat_hint(self):
        self.assertIsNotNone(self.run_proof(["5 1 0 -3 0"]))

    def test_rejects_a_deleted_clause_used_as_a_hint(self):
        self.assertIsNotNone(self.run_proof(["4 d 1 0", "5 1 0 1 2 0", "6 0 5 3 4 0"]))

    def test_rejects_hints_after_the_conflict(self):
        self.assertIsNotNone(self.run_proof(["5 1 0 1 2 3 0", "6 0 5 3 4 0"]))

    def test_rejects_minus_zero_as_a_terminator(self):
        self.assertIsNotNone(self.run_proof(["4 d 1 -0", "5 1 0 1 2 0", "6 0 5 3 4 0"]))

    def test_rejects_a_deletion_line_with_a_negative_id(self):
        self.assertIsNotNone(self.run_proof(["4 d -1 0", "5 1 0 1 2 0", "6 0 5 3 4 0"]))

    def test_rejects_a_triangulation_line_without_triangles(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.lrat.xz"
            with lzma.open(path, "wt") as f:
                f.write("t \n5 0 1 0\n")
            with self.assertRaises(ValueError):
                list(V.read_refutations(path))

    def test_rejects_a_changed_line_of_a_shipped_refutation(self):
        triangles, lines = next(V.read_refutations(V.REFUTATIONS))
        _, clauses = V.immersion_cnf(triangles)
        lemma = next(k for k, line in enumerate(lines) if line.split()[1] != "d")
        parts = lines[lemma].split()
        zero = parts.index("0")
        tampered = list(lines)
        tampered[lemma] = " ".join(parts[:zero + 1] + parts[zero + 2:]) + "\n"
        for proof, expect_ok in ((lines, True), (tampered, False)):
            checker = V.LratChecker(clauses)
            problem = None
            for line in proof:
                problem = checker.step(line)
                if problem:
                    break
            self.assertEqual(problem is None and checker.refuted, expect_ok)


class VerifyTest(unittest.TestCase):
    def test_verify_passes_on_the_shipped_files(self):
        run = subprocess.run([sys.executable, "-E", "-B", "-O", str(HERE / "verify.py")], capture_output=True,
                             text=True, timeout=1200)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("All checks passed", run.stdout)

    def test_verify_without_refutations_ends_with_status_2_and_claims_nothing(self):
        run = subprocess.run([sys.executable, "-E", "-B", "-O", str(HERE / "verify.py"), "--skip-refutations"],
                             capture_output=True, text=True, timeout=1200)
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("does not prove the theorem", run.stdout)
        self.assertNotIn("All checks passed", run.stdout)


if __name__ == "__main__":
    unittest.main()
