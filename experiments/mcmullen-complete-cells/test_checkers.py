import importlib.util
import itertools
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).parent
CERT = HERE / "certificates"


def run(*args, stdin=None):
    return subprocess.run([str(a) for a in args], input=stdin, capture_output=True, text=True)


def script(name, *args):
    return run(sys.executable, "-B", HERE / name, *args)


class ChirotopeCheckerTests(unittest.TestCase):
    def test_reports_no_complete_cell_for_the_rank_7_matroids_on_15_elements(self):
        for name in ("rank7-15-elements-walk-seed-%d.chirotope" % seed for seed in (12, 14, 31, 32)):
            done = script("om_cells.py", 15, 7, CERT / name)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("Grassmann-Pluecker violations 0, topes 12952 (expected 12952)", done.stdout)
            self.assertIn("the circuits and the cocircuits disagree: 0\n", done.stdout)
            self.assertIn("complete cells: 0\n", done.stdout)

    def test_lists_four_complete_cells_that_differ_on_four_disjoint_triples_for_the_rank_6_matroids_on_12_elements(self):
        for seed in range(11, 19):
            done = script("om_cells.py", 12, 6, CERT / ("rank6-12-elements-four-complete-cells-walk-seed-%d.chirotope" % seed), "--cells")
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("complete cells: 4\n", done.stdout)
            cells = [line.strip() for line in done.stdout.splitlines() if len(line.strip()) == 12 and set(line.strip()) <= set("+-")]
            self.assertEqual(len(cells), 4, seed)
            flips = []
            for a, b in itertools.combinations(cells, 2):
                differ = {e for e in range(12) if a[e] != b[e]}
                # a cell and its opposite are the same cell
                flips.append(min(differ, set(range(12)) - differ, key=len))
            triples = [f for f in flips if len(f) == 3]
            self.assertEqual(sorted(len(f) for f in flips), [3, 3, 3, 3, 6, 6], seed)
            self.assertEqual(sorted(e for t in triples for e in t), list(range(12)), seed)

    def test_fails_on_signs_that_break_a_grassmann_pluecker_relation(self):
        signs = (CERT / "rank6-12-elements-four-complete-cells-walk-seed-11.chirotope").read_text().strip()
        flipped = ("-" if signs[0] == "+" else "+") + signs[1:]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "flipped.chirotope"
            path.write_text(flipped + "\n")
            done = script("om_cells.py", 12, 6, path)
        self.assertEqual(done.returncode, 1)
        self.assertNotIn("violations 0,", done.stdout)


class MatrixCheckerTests(unittest.TestCase):
    def test_reports_no_complete_cell_for_the_ten_hyperplanes_of_rank_5(self):
        done = script("matrix_cells.py", CERT / "rank5-10-hyperplanes.matrix", 0)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("cells 256 (expected 256)", done.stdout)
        self.assertIn("complete cells: 0\n", done.stdout)

    def test_reports_no_complete_cell_for_the_thirteen_hyperplanes_of_rank_6(self):
        done = script("matrix_cells.py", CERT / "rank6-13-hyperplanes.matrix", 0)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("complete cells: 0\n", done.stdout)

    def test_reports_three_complete_cells_for_the_fifteen_hyperplanes_of_rank_7(self):
        done = script("matrix_cells.py", CERT / "rank7-15-hyperplanes-three-complete-cells.matrix", 0)
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn("cells 6476 (expected 6476)", done.stdout)
        self.assertIn("complete cells: 3\n", done.stdout)

    def test_counts_the_complete_cell_of_five_lines_in_the_plane(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "lines.matrix"
            path.write_text("5 3\n" + "".join("1 %d %d\n" % (t, t * t) for t in range(1, 6)))
            done = script("matrix_cells.py", path, 0)
        self.assertEqual(done.returncode, 1)
        self.assertIn("complete cells: 1\n", done.stdout)

    def test_reads_a_matrix_whose_rows_look_like_a_header(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "points.matrix"
            path.write_text("progress 1\n4 2\n1 0\n1 1\n1 2\n1 3\n")
            done = script("matrix_cells.py", path, 0)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("cells 4 (expected 4)", done.stdout)
        self.assertIn("complete cells: 0\n", done.stdout)

    def test_reads_the_last_matrix_of_a_file_that_holds_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "two.matrix"
            path.write_text("3 2\n1 0\n0 1\n1 1\nsweep 1\n5 3\n" + "".join("1 %d %d\n" % (t, t * t) for t in range(1, 6)))
            done = script("matrix_cells.py", path, 0)
        self.assertIn("cells 11 (expected 11)", done.stdout)
        self.assertIn("complete cells: 1\n", done.stdout)

    def test_refuses_a_matrix_with_a_zero_minor(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "dependent.matrix"
            path.write_text("4 3\n1 0 0\n0 1 0\n1 1 0\n0 0 1\n")
            done = script("matrix_cells.py", path, 0)
        self.assertEqual(done.returncode, 2)
        self.assertIn("not in general position", done.stdout)

    def test_round_matrix_scales_every_row_to_the_given_largest_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "m.matrix"
            path.write_text("2 2\n0.5 -0.25\n3 1.5\n")
            done = script("round_matrix.py", path, 10)
        self.assertEqual(done.stdout, "2 2\n10 -5\n10 5\n")


def minors_of(rows, r):
    def det(m):
        m = [[Fraction(x) for x in row] for row in m]
        d = Fraction(1)
        for c in range(len(m)):
            p = next(i for i in range(c, len(m)) if m[i][c] != 0)
            if p != c:
                m[p], m[c] = m[c], m[p]
                d = -d
            d *= m[c][c]
            for i in range(c + 1, len(m)):
                f = m[i][c] / m[c][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
        return d
    return {sum(1 << e for e in b): det([rows[e] for e in b]) for b in itertools.combinations(range(len(rows)), r)}


class FinalPolynomialTests(unittest.TestCase):
    SEEDS = (12, 14, 31, 32)

    def files(self, seed):
        stem = "rank7-15-elements-walk-seed-%d" % seed
        return CERT / (stem + ".chirotope"), CERT / (stem + ".final-polynomial")

    def test_accepts_the_proofs_that_the_rank_7_matroids_have_no_realization(self):
        for seed in self.SEEDS:
            done = script("check_final_polynomial.py", 15, 7, *self.files(seed))
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("the weighted sum is zero: no real matrix has this chirotope\n", done.stdout)

    def test_rejects_a_proof_with_one_weight_changed(self):
        chirotope, proof = self.files(12)
        lines = proof.read_text().splitlines()
        first = lines[0].split()
        lines[0] = " ".join([str(int(first[0]) + 1)] + first[1:])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "changed.final-polynomial"
            path.write_text("\n".join(lines) + "\n")
            done = script("check_final_polynomial.py", 15, 7, chirotope, path)
        self.assertEqual(done.returncode, 1)
        self.assertIn("the weighted sum is not zero", done.stdout)

    def test_rejects_an_inequality_with_its_two_sides_exchanged(self):
        chirotope, proof = self.files(12)
        lines = proof.read_text().splitlines()
        w, b1, b2, s1, s2 = lines[0].split()
        lines[0] = " ".join([w, s1, s2, b1, b2])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "exchanged.final-polynomial"
            path.write_text("\n".join(lines) + "\n")
            done = script("check_final_polynomial.py", 15, 7, chirotope, path)
        self.assertEqual(done.returncode, 1)
        self.assertIn("line 1 does not follow from the signs", done.stdout)

    def test_rejects_a_basis_written_with_a_repeated_element(self):
        chirotope, proof = self.files(14)
        lines = proof.read_text().splitlines()
        w, b1, b2, s1, s2 = lines[0].split()
        self.assertEqual(b1, "0,2,3,5,10,13,14")
        lines[0] = " ".join([w, "0,1,1,3,5,10,13,14", b2, s1, s2])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "repeated.final-polynomial"
            path.write_text("\n".join(lines) + "\n")
            done = script("check_final_polynomial.py", 15, 7, chirotope, path)
        self.assertEqual(done.returncode, 1)
        self.assertIn("line 1 is not a positive integer and four bases of 7 elements", done.stdout)

    def test_accepts_only_inequalities_that_hold_for_the_minors_of_a_matrix(self):
        sys.path.insert(0, str(HERE))
        try:
            from check_final_polynomial import follows
        finally:
            sys.path.remove(str(HERE))
        rows = [[int(t) for t in line.split()] for line in (CERT / "rank5-10-hyperplanes.matrix").read_text().splitlines()[1:]]
        n, r = 10, 5
        minor = minors_of(rows, r)
        chi = {b: (1 if v > 0 else -1) for b, v in minor.items()}
        accepted = 0
        for tau in itertools.combinations(range(n), r - 2):
            t = sum(1 << e for e in tau)
            for a, b, c, d in itertools.combinations([1 << e for e in range(n) if e not in tau], 4):
                pairings = [(t | a | b, t | c | d), (t | a | c, t | b | d), (t | a | d, t | b | c)]
                for big, small in itertools.permutations(pairings, 2):
                    if follows(chi, r, big[0], big[1], small[0], small[1]):
                        accepted += 1
                        self.assertGreater(abs(minor[big[0]] * minor[big[1]]), abs(minor[small[0]] * minor[small[1]]))
        self.assertEqual(accepted, 8400)


@unittest.skipUnless(importlib.util.find_spec("scipy"), "needs SciPy")
class FinalPolynomialSearchTests(unittest.TestCase):
    def test_finds_no_proof_for_the_chirotope_of_a_matrix(self):
        with tempfile.TemporaryDirectory() as tmp:
            done = script("final_polynomial.py", 10, 5, CERT / "rank5-10-hyperplanes.matrix", Path(tmp) / "none", "--matrix")
        self.assertEqual(done.returncode, 3, done.stdout + done.stderr)
        self.assertIn("no biquadratic final polynomial", done.stdout)

    def test_finds_a_proof_that_the_checker_accepts_for_a_minor_on_11_elements(self):
        chirotope = CERT / "rank7-15-elements-walk-seed-12.chirotope"
        proof = CERT / "rank7-15-elements-walk-seed-12.final-polynomial"
        used = {int(e) for line in proof.read_text().splitlines() for basis in line.split()[1:] for e in basis.split(",")}
        self.assertEqual(len(used), 11)
        signs = chirotope.read_text().strip()
        masks = sorted(sum(1 << e for e in c) for c in itertools.combinations(range(15), 7))
        kept = sum(1 << e for e in used)
        minor = "".join(s for m, s in zip(masks, signs) if m & ~kept == 0)
        with tempfile.TemporaryDirectory() as tmp:
            path, out = Path(tmp) / "minor.chirotope", Path(tmp) / "minor.final-polynomial"
            path.write_text(minor + "\n")
            found = script("final_polynomial.py", 11, 7, path, out)
            self.assertEqual(found.returncode, 0, found.stdout + found.stderr)
            check = script("check_final_polynomial.py", 11, 7, path, out)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)


@unittest.skipUnless(shutil.which("cc"), "needs a C compiler")
class WalkTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        for name in ("om_walk", "matrix_walk"):
            build = run("cc", "-O2", "-o", cls.dir / name, HERE / (name + ".c"), "-lm")
            assert build.returncode == 0, build.stderr
        cls.start = cls.dir / "start.matrix"
        cls.start.write_text(script("gen_matrix.py", 6, 3, 1).stdout)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_om_walk_finds_a_rank_3_matroid_on_6_elements_that_om_cells_confirms(self):
        done = run(self.dir / "om_walk", self.start, 20, 1)
        self.assertEqual(done.returncode, 0, done.stdout[-300:] + done.stderr)
        self.assertIn("FOUND", done.stdout)
        out = self.dir / "walk.out"
        out.write_text(done.stdout)
        check = script("om_cells.py", 6, 3, out)
        self.assertEqual(check.returncode, 0, check.stdout)
        self.assertIn("complete cells: 0\n", check.stdout)

    def test_matrix_walk_finds_six_lines_that_matrix_cells_confirms(self):
        done = run(self.dir / "matrix_walk", self.start, 20, 1, 100000, 0.1, 1.0, 0.05, 50, "-", 10)
        self.assertEqual(done.returncode, 0, done.stdout[-300:] + done.stderr)
        self.assertIn("FOUND", done.stdout)
        out = self.dir / "matrix.out"
        out.write_text(done.stdout)
        check = script("matrix_cells.py", out, 9)
        self.assertEqual(check.returncode, 0, check.stdout)


@unittest.skipUnless(shutil.which("cadical"), "needs the CaDiCaL solver")
class FormulaTests(unittest.TestCase):
    def solve(self, tmp, r, n, *flags):
        cnf = Path(tmp) / "f.cnf"
        made = script("om_cnf.py", r, n, cnf, *flags)
        self.assertEqual(made.returncode, 0, made.stderr)
        return run("cadical", "-q", cnf)

    def test_formula_is_unsatisfiable_for_rank_3_on_5_elements_and_rank_4_on_7(self):
        with tempfile.TemporaryDirectory() as tmp:
            for r, n in ((3, 5), (4, 7)):
                for flags in (("--old-symmetry",), ("--simplex", "--order")):
                    self.assertIn("s UNSATISFIABLE", self.solve(tmp, r, n, *flags).stdout, (r, n, flags))

    def test_model_for_rank_4_on_8_elements_is_a_chirotope_with_no_complete_cell(self):
        with tempfile.TemporaryDirectory() as tmp:
            for flags in (("--old-symmetry",), ("--simplex", "--order")):
                done = self.solve(tmp, 4, 8, *flags)
                self.assertIn("s SATISFIABLE", done.stdout)
                log = Path(tmp) / "model.log"
                log.write_text(done.stdout)
                chirotope = Path(tmp) / "model.chirotope"
                chirotope.write_text(script("model_chirotope.py", 8, 4, log).stdout)
                check = script("om_cells.py", 8, 4, chirotope)
                self.assertEqual(check.returncode, 0, check.stdout)
                self.assertIn("complete cells: 0\n", check.stdout)

    def test_canonical_cell_formula_is_unsatisfiable_for_rank_4_on_7_elements(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertIn("s UNSATISFIABLE", self.solve(tmp, 4, 7, "--simplex", "--canonical-test").stdout)


if __name__ == "__main__":
    unittest.main()
