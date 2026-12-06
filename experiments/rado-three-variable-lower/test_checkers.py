import json, os, shutil, subprocess, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from verify_log import log_ok
from verify_padic import brute_ok, p_class_fn, padic_ok


class CheckerTests(unittest.TestCase):
    def test_optimized_commands_reject_a_monochromatic_certificate(self):
        directory = Path(__file__).parent
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "certificate.jsonl"
            for script, system, args, witness in (
                ("verify_log.py", ["r", 41, 20, 1, 4], [], "LOG FAIL"),
                ("verify_padic.py", ["p", 5, 1, 1], ["32", "0", "1"], "PADIC FAIL"),
                ("search/check_cert.py", ["p", 5, 1, 1], ["32"], "Monochromatic class triple"),
            ):
                with self.subTest(script=script):
                    path.write_text(json.dumps({"abc": [1, 8, 3], "systems": [system], "col": [0, 0, 0, 0]}))
                    result = run(sys.executable, "-E", "-B", "-O", directory / script, path, *args)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(witness, result.stdout + result.stderr)

    def test_padic_check_accepts_the_last_base_five_digit_for_2x_plus_7y_equals_z(self):
        self.assertEqual(padic_ok((2, 7, 1), 5, 1, 1, [0, 1, 2, 3]), (True, None))

    def test_padic_check_rejects_a_colouring_with_a_monochromatic_solution(self):
        ok, witness = padic_ok((2, 7, 1), 5, 1, 1, [0, 0, 0, 0])
        self.assertFalse(ok)
        self.assertFalse(brute_ok((2, 7, 1), p_class_fn(5, 1, 1), [0, 0, 0, 0], 50)[0])

    def test_padic_check_refuses_a_malformed_class_system(self):
        for p, m, k, col in ((5, 0, 1, []), (5, 1, 0, [0]), (4, 1, 1, [0, 1]), (5, 1, 1, [0, 1, 2]), (5, 1, 1, [0, 1, 2, 4])):
            with self.assertRaises(ValueError):
                padic_ok((1, 1, 2), p, m, k, col)

    def test_log_check_accepts_base_41_over_20_with_four_cells_for_x_plus_8y_equals_3z(self):
        self.assertEqual(log_ok((1, 8, 3), 41, 20, 1, 4, [0, 1, 2, 3]), (True, None))

    def test_log_check_rejects_one_colour(self):
        self.assertFalse(log_ok((1, 8, 3), 41, 20, 1, 4, [0, 0, 0, 0])[0])

    def test_log_check_refuses_a_malformed_class_system(self):
        for num, den, q, M, col in ((41, 20, 1, 0, []), (20, 20, 1, 4, [0, 1, 2, 3]), (41, 20, 1, 4, [0, 1, 2])):
            with self.assertRaises(ValueError):
                log_ok((1, 8, 3), num, den, q, M, col)


CNC = Path(__file__).parent / "cnc"


def run(*args, stdin=None):
    # treecheck runs once and exits without freeing, so its sanitizer build must not report leaks
    env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=0"}
    return subprocess.run([str(a) for a in args], input=stdin, capture_output=True, text=True, env=env)


@unittest.skipUnless(shutil.which("cc"), "needs a C compiler")
class CoverCheckTests(unittest.TestCase):
    """Two numbers, two colours: variables 1, 2 colour number 1 and variables 3, 4 colour number 2."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = Path(cls.tmp.name) / "treecheck"
        build = ["cc", "-O1", "-o", str(cls.exe), str(CNC / "treecheck.c")]
        checked = build + ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
        if subprocess.run(checked, capture_output=True).returncode != 0:
            subprocess.run(build, check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def treecheck(self, clauses, tree, leaves):
        d = Path(self.tmp.name)
        (d / "f.cnf").write_text("p cnf 4 %d\n" % len(clauses) + "".join(c + " 0\n" for c in clauses))
        (d / "leaves.txt").write_text("".join(leaf + " 0\n" for leaf in leaves))
        return run(self.exe, d / "f.cnf", 2, d / "leaves.txt", stdin=tree)

    def test_cover_check_accepts_a_tree_whose_dropped_colour_is_refuted_by_unit_propagation(self):
        r = self.treecheck(["1 2", "3 4", "-1 -3", "-1 -4"], "1 0 1 1\n", ["2"])
        self.assertEqual(r.returncode, 0)
        self.assertIn("TREE COVERS", r.stdout)

    def test_cover_check_accepts_an_empty_tree_whose_root_is_listed_as_a_leaf(self):
        r = self.treecheck(["1 2", "3 4"], "", [""])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("TREE COVERS", r.stdout)

    def test_cover_check_accepts_a_tree_of_depth_two(self):
        r = self.treecheck(["1 2", "3 4"], "1 0 2 0 1\n2 1 1 2 0 1\n", ["2", "1 3", "1 4"])
        self.assertEqual(r.returncode, 0)
        self.assertIn("leaves listed 3", r.stdout)

    def test_cover_check_rejects_a_tree_with_a_child_that_is_not_listed_as_a_leaf(self):
        r = self.treecheck(["1 2", "3 4", "-1 -3", "-1 -4"], "1 0 1 1\n", [])
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("TREE COVERS", r.stdout)

    def test_cover_check_rejects_a_leaf_list_that_differs_from_a_child_in_one_literal(self):
        r = self.treecheck(["1 2", "3 4"], "1 0 2 0 1\n2 1 1 2 0 1\n", ["2", "1 3", "2 4"])
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("TREE COVERS", r.stdout)

    def test_cover_check_rejects_a_tree_that_drops_a_colour_unit_propagation_does_not_refute(self):
        r = self.treecheck(["1 2", "3 4"], "1 0 1 1\n", ["2"])
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("TREE COVERS", r.stdout)


class CertificateSummaryTests(unittest.TestCase):
    def summary(self, records, *extra):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "leaves.txt").write_text("5 9 0\n6 0\n")
            (d / "cert.jsonl").write_text("".join(json.dumps(r) + "\n" for r in records))
            r = run(sys.executable, "-B", CNC / "cert_summary.py", d / "leaves.txt", d / "cert.jsonl", *[str(e).replace("OUT", str(d / "out.jsonl")) for e in extra])
            out = (d / "out.jsonl").read_text() if (d / "out.jsonl").exists() else None
            return r, out

    def test_summary_accepts_one_verified_record_for_every_leaf_and_writes_them_in_leaf_order(self):
        records = [{"cube": [6], "verified": True, "solver": 20, "sec": 2.0}, {"cube": [5, 9], "verified": True, "solver": 20, "sec": 1.0}]
        r, out = self.summary(records, "--write", "OUT")
        self.assertEqual(r.returncode, 0)
        self.assertIn("leaves 2 verified 2 missing 0", r.stdout)
        self.assertEqual([json.loads(line)["cube"] for line in out.splitlines()], [[5, 9], [6]])

    def test_summary_fails_when_a_leaf_has_only_a_failed_record(self):
        records = [{"cube": [6], "verified": False, "solver": 0, "sec": 2.0}, {"cube": [5, 9], "verified": True, "solver": 20, "sec": 1.0}]
        r, _ = self.summary(records)
        self.assertEqual(r.returncode, 1)
        self.assertIn("missing 1 of them with a failed record 1", r.stdout)

    def test_summary_fails_when_a_leaf_has_no_record(self):
        r, _ = self.summary([{"cube": [5, 9], "verified": True, "solver": 20, "sec": 1.0}])
        self.assertEqual(r.returncode, 1)


class ColouringCheckTests(unittest.TestCase):
    def colouring(self, digits):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "colouring.txt"
            path.write_text(digits + "\n")
            return run(sys.executable, "-B", CNC / "check_colouring.py", 1, 1, 1, path)

    def test_colouring_check_accepts_the_sum_free_colouring_of_one_to_four(self):
        r = self.colouring("1221")
        self.assertEqual(r.returncode, 0)
        self.assertIn("numbers 4 colours 2 solutions 6 monochromatic 0", r.stdout)

    def test_colouring_check_fails_on_a_monochromatic_solution(self):
        r = self.colouring("11")
        self.assertEqual(r.returncode, 1)
        self.assertIn("monochromatic 1", r.stdout)


if __name__ == "__main__":
    unittest.main()
