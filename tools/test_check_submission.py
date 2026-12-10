import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_prior_art  # noqa: E402
import check_submission as cs  # noqa: E402


def make_prior_work_markdown(venues: tuple[str, ...] = check_prior_art.ALL_VENUES) -> str:
    report = check_prior_art.PriorArtReport(
        checked_at="2026-12-04T00:00:00Z",
        upstream_repo="google-deepmind/formal-conjectures",
        queries=("sample conjecture",),
        declarations=(),
        constants=(),
        excluded_repos=(),
        status="none_found",
        venues=tuple(
            check_prior_art.VenueResult(v, "ok", ("sample conjecture",), ())
            for v in venues
        ),
        limit=check_prior_art.DEFAULT_LIMIT,
    )
    return check_prior_art.format_markdown(report)


def run_cli(argv: list[str], *, env_override: dict[str, str | None] | None = None) -> tuple[int, str, str]:
    stdout = io.StringIO()
    stderr = io.StringIO()
    saved: dict[str, str | None] = {}
    if env_override:
        for key, value in env_override.items():
            saved[key] = os.environ.get(key)
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
    try:
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            code = cs.main(argv)
    finally:
        for key, value in saved.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
    return code, stdout.getvalue(), stderr.getvalue()


class PrivacyCheckTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def test_detects_generic_personal_paths_secrets_and_non_doc_ips(self) -> None:
        samples = [
            "path = '" + "/" + "home" + "/alice/work/file.py'",
            "mac = '" + "/" + "Users" + "/bob/repo'",
            "win = r'C:" + "\\" + "Users" + "\\" + "carol" + "\\" + "proj'",
            "-" * 5 + "BEGIN OPENSSH PRIVATE KEY" + "-" * 5,
            "tok1 = '" + "ghp_" + "A1b2C3d4E5f6G7h8I9j0K1l2'",
            "tok2 = '" + "github_pat_" + "11ABCDEFG_0123456789abcdef'",
            "tok3 = '" + "sk-" + "proj-0123456789abcdefghijkl'",
            "tok4 = '" + "AIza" + "0123456789abcdefghijklmnopqrstuv'",
            "tok5 = '" + "AKIA" + "0123456789ABCDEF'",
            "api_" + 'key = "SecretValue123456789"',
            "url = 'http://10." + "20.30.40:8080/api'",
            "cmd = 'ssh ops@" + "198.51.101.9'",
            "cmd2 = 'scp -P 2222 " + "203.0.114.5:/tmp/x .'",
        ]
        target = self.root / "notes.txt"
        target.write_text("\n".join(samples) + "\n", encoding="utf-8")

        findings = cs.check_privacy(self.root, [target])
        found_lines = {f.line for f in findings}
        self.assertEqual(found_lines, set(range(1, len(samples) + 1)))
        self.assertTrue(all(f.check == "privacy" and f.severity == "error" for f in findings))

    def test_allows_documentation_and_loopback_ips_and_skips_binary_files(self) -> None:
        safe_lines = [
            "local = 'http://127.0.0.1:8000/status'",
            "bind = 'http://0.0.0.0:9000'",
            "doc1 = 'https://192.0.2.15/example'",
            "doc2 = 'ssh user@198.51.100.42'",
            "doc3 = 'scp 203.0.113.7:/data/out.csv .'",
            "version = '3.12.3.1'",
            "placeholder = '/home/<user>/repo'",
        ]
        safe_file = self.root / "safe.md"
        safe_file.write_text("\n".join(safe_lines) + "\n", encoding="utf-8")

        binary_file = self.root / "raw.txt"
        binary_file.write_bytes(b"\xff\xfe\x00\x01not-utf8")

        findings = cs.check_privacy(self.root, [safe_file, binary_file])
        self.assertEqual(findings, [])

    def test_enforces_extra_deny_file_and_env_patterns(self) -> None:
        doc = self.root / "README.md"
        doc.write_text("line1 clean\nline2 secret-codename-alpha\nline3 internal-host-beta\n", encoding="utf-8")

        deny_file = self.root / "deny.txt"
        deny_file.write_text("# comment\n\nsecret-codename-[a-z]+\n", encoding="utf-8")

        code, out, err = run_cli(
            ["--root", str(self.root), "--extra-deny-file", str(deny_file), "--json", "README.md"],
            env_override={cs.DENY_PATTERNS_ENV: "# ignored\ninternal-host-[a-z]+\n"},
        )
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        self.assertFalse(payload["passed"])
        lines = [item["line"] for item in payload["findings"]]
        self.assertEqual(lines, [2, 3])

    def test_rejects_invalid_extra_deny_regex_with_exit_code_2(self) -> None:
        doc = self.root / "README.md"
        doc.write_text("clean\n", encoding="utf-8")
        bad_deny = self.root / "bad.txt"
        bad_deny.write_text("[unclosed\n", encoding="utf-8")

        code, _, err = run_cli(
            ["--root", str(self.root), "--extra-deny-file", str(bad_deny), "README.md"]
        )
        self.assertEqual(code, 2)
        self.assertIn("Invalid deny regex", err)

    def test_check_submission_passes_its_own_privacy_scan(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        script_path = repo_root / "tools" / "check_submission.py"
        findings = cs.check_privacy(repo_root, [script_path])
        self.assertEqual(findings, [])


class VerifierAssertTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.exp_dir = self.root / "experiments" / "sample-exp"
        self.exp_dir.mkdir(parents=True)

    def test_flags_asserts_in_experiment_verifiers_and_ignores_tests_and_tools(self) -> None:
        verifier = self.exp_dir / "verify_result.py"
        verifier.write_text(
            "def check(x):\n"
            "    assert x > 0\n"
            "    if x == 1:\n"
            "        assert x != 2\n",
            encoding="utf-8",
        )
        nested = self.exp_dir / "independent" / "check_dual.py"
        nested.parent.mkdir()
        nested.write_text("assert True\n", encoding="utf-8")

        test_a = self.exp_dir / "test_verify.py"
        test_a.write_text("assert True\n", encoding="utf-8")
        test_b = self.exp_dir / "verify_test.py"
        test_b.write_text("assert True\n", encoding="utf-8")
        conftest = self.exp_dir / "conftest.py"
        conftest.write_text("assert True\n", encoding="utf-8")

        outside = self.root / "tools" / "helper.py"
        outside.parent.mkdir()
        outside.write_text("assert True\n", encoding="utf-8")

        findings = cs.check_verifier_asserts(
            self.root, [verifier, nested, test_a, test_b, conftest, outside]
        )
        observed = [(f.path, f.line) for f in findings]
        self.assertEqual(
            observed,
            [
                ("experiments/sample-exp/verify_result.py", 2),
                ("experiments/sample-exp/verify_result.py", 4),
                ("experiments/sample-exp/independent/check_dual.py", 1),
            ],
        )
        self.assertIn("RuntimeError", findings[0].message)
        self.assertIn("-O", findings[0].message)

    def test_reports_syntax_error_in_experiment_script(self) -> None:
        broken = self.exp_dir / "verify_broken.py"
        broken.write_text("def broken(:\n    pass\n", encoding="utf-8")

        findings = cs.check_verifier_asserts(self.root, [broken])
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].check, "verifier_asserts")
        self.assertEqual(findings[0].path, "experiments/sample-exp/verify_broken.py")


class LratCheckerPolicyTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.exp_dir = self.root / "experiments" / "sat-exp"
        self.exp_dir.mkdir(parents=True)

    def test_rejects_unsound_lrat_check_and_allows_comments_docstrings_and_cake_lpr(self) -> None:
        bad_sh = self.exp_dir / "certify_bad.sh"
        bad_sh.write_text(
            "#!/bin/bash\n"
            "# Replaces lrat-check and c VERIFIED\n"
            '"$LRAT_CHECK" a.cnf a.lrat > out.log\n'
            "grep -c '^c VERIFIED' out.log\n",
            encoding="utf-8",
        )
        good_sh = self.exp_dir / "certify_good.sh"
        good_sh.write_text(
            "#!/bin/bash\n"
            "# Replaced drat-trim lrat-check (c VERIFIED) with cake_lpr\n"
            '"$CAKE_LPR" a.cnf a.lrat > out.log  # replaces lrat-check\n'
            "grep -cx 's VERIFIED UNSAT' out.log\n",
            encoding="utf-8",
        )
        bad_py = self.exp_dir / "certify_bad.py"
        bad_py.write_text(
            '"""Historical note: formerly called lrat-check and checked c VERIFIED."""\n'
            "import subprocess\n"
            "# comment mentioning lrat-check and LRAT_CHECK\n"
            'proc = subprocess.run(["lrat-check", "a.cnf", "a.lrat"], text=True)\n'
            'ok = "c VERIFIED" in proc.stdout\n',
            encoding="utf-8",
        )
        good_py = self.exp_dir / "certify_good.py"
        good_py.write_text(
            '"""Uses cake_lpr instead of lrat-check."""\n'
            "import subprocess\n"
            'proc = subprocess.run(["cake_lpr", "a.cnf", "a.lrat"], text=True)\n'
            'ok = "s VERIFIED UNSAT" in proc.stdout.splitlines()\n',
            encoding="utf-8",
        )
        test_py = self.exp_dir / "test_lrat.py"
        test_py.write_text('CMD = "lrat-check"\n', encoding="utf-8")
        tool_py = self.root / "tools" / "helper.py"
        tool_py.parent.mkdir()
        tool_py.write_text('CMD = "lrat-check"\n', encoding="utf-8")

        findings = cs.check_lrat_checker(
            self.root, [bad_sh, good_sh, bad_py, good_py, test_py, tool_py]
        )
        observed = [(f.path, f.line) for f in findings]
        self.assertEqual(
            observed,
            [
                ("experiments/sat-exp/certify_bad.sh", 3),
                ("experiments/sat-exp/certify_bad.sh", 4),
                ("experiments/sat-exp/certify_bad.py", 4),
                ("experiments/sat-exp/certify_bad.py", 5),
            ],
        )
        self.assertTrue(all(f.check == "lrat_checker" and f.severity == "error" for f in findings))
        self.assertIn("cake_lpr", findings[0].message)
        self.assertIn("s VERIFIED UNSAT", findings[0].message)
        self.assertIn("drat-trim#42", findings[0].message)


class LeanStaticCheckTest(unittest.TestCase):
    def test_strips_nested_comments_strings_and_char_literals_preserving_lines(self) -> None:
        source = (
            "import Mathlib.Data.Real.Basic\n"
            "-- sorry native_decide import Mathlib\n"
            "/- outer sorry\n"
            "   /- nested axiom foo : Prop -/\n"
            "   still inside comment: native_decide -/\n"
            'def s := "sorry with \\"escaped\\" and axiom"\n'
            'def r := r#"sorry inside raw string"#\n'
            "def c := '\"'\n"
            "theorem ok : True := trivial\n"
        )
        stripped = cs.strip_lean_comments_and_strings(source)
        self.assertEqual(len(stripped.splitlines()), len(source.splitlines()))
        self.assertEqual(cs.check_lean_static_text(source, "TruthMines/Demo/Basic.lean"), [])

    def test_detects_broad_imports_sorry_native_decide_axiom_and_suppression_directives(self) -> None:
        source = (
            "import Mathlib\n"
            "import FormalConjecturesUtil\n"
            "-- set_option warn . sorry false\n"
            'def msg := "guard_msgs"\n'
            "/- debug.skipKernelTC -/\n"
            "private axiom fake_ax : False\n"
            "theorem t1 : True := by sorry\n"
            "theorem t2 : 1 = 1 := by native_decide\n"
        )
        findings = cs.check_lean_static_text(source, "TruthMines/Bad/Proof.lean")
        by_line = {(f.line, f.message) for f in findings}

        self.assertTrue(any(line == 1 and "Mathlib" in msg for line, msg in by_line))
        self.assertTrue(any(line == 2 and "FormalConjecturesUtil" in msg for line, msg in by_line))
        self.assertTrue(any(line == 3 and "warn.sorry" in msg for line, msg in by_line))
        self.assertTrue(any(line == 4 and "guard_msgs" in msg for line, msg in by_line))
        self.assertTrue(any(line == 5 and "skipKernelTC" in msg for line, msg in by_line))
        self.assertTrue(any(line == 6 and "axiom" in msg for line, msg in by_line))
        self.assertTrue(any(line == 7 and "sorry" in msg for line, msg in by_line))
        self.assertTrue(any(line == 8 and "native_decide" in msg for line, msg in by_line))

    def test_excludes_lean_files_under_tools(self) -> None:
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        tool_lean = root / "tools" / "audit_env.lean"
        tool_lean.parent.mkdir()
        tool_lean.write_text("import Mathlib\n-- warn.sorry guard_msgs skipKernelTC\nsorry\n", encoding="utf-8")

        self.assertEqual(cs.check_lean_static(root, [tool_lean]), [])


class PriorWorkAndVerifiersIntegrationTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.exp_dir = self.root / "experiments" / "demo-bound"
        self.exp_dir.mkdir(parents=True)

    def test_enforces_ten_venues_by_default_and_supports_legacy_override(self) -> None:
        legacy_venues = tuple(
            v for v in check_prior_art.ALL_VENUES if v not in ("hexagon", "zenodo")
        )
        (self.exp_dir / "prior-work.md").write_text(
            make_prior_work_markdown(legacy_venues), encoding="utf-8"
        )

        code_strict, out_strict, _ = run_cli(
            ["--root", str(self.root), "--json", "experiments/demo-bound"]
        )
        self.assertEqual(code_strict, 1)
        payload = json.loads(out_strict)
        messages = [f["message"] for f in payload["findings"]]
        self.assertTrue(any("hexagon" in m for m in messages))
        self.assertTrue(any("zenodo" in m for m in messages))

        code_legacy, out_legacy, _ = run_cli(
            ["--root", str(self.root), "--allow-legacy-venues", "--json", "experiments/demo-bound"]
        )
        self.assertEqual(code_legacy, 0)
        self.assertTrue(json.loads(out_legacy)["passed"])

        (self.exp_dir / "prior-work.md").write_text(
            make_prior_work_markdown(check_prior_art.ALL_VENUES), encoding="utf-8"
        )
        code_full, _, _ = run_cli(["--root", str(self.root), "experiments/demo-bound"])
        self.assertEqual(code_full, 0)

    def test_checks_open_question_search_keys_on_lean_targets(self) -> None:
        lean_file = self.root / "TruthMines" / "Sample" / "Questions.lean"
        lean_file.parent.mkdir(parents=True)
        lean_file.write_text("@[open_question]\ndef Q : Prop := True\n", encoding="utf-8")

        code, out, _ = run_cli(["--root", str(self.root), "--json", "TruthMines/Sample/Questions.lean"])
        self.assertEqual(code, 1)
        payload = json.loads(out)
        self.assertEqual([f["check"] for f in payload["findings"]], ["prior_work"])
        self.assertIn("search_keys", payload["findings"][0]["message"])

    def test_run_verifiers_executes_under_dash_O_and_catches_failures_and_timeouts(self) -> None:
        (self.exp_dir / "prior-work.md").write_text(
            make_prior_work_markdown(), encoding="utf-8"
        )
        good = self.exp_dir / "verify_ok.py"
        good.write_text(
            "if __debug__:\n"
            "    raise RuntimeError('expected python -O')\n"
            "print('verified')\n",
            encoding="utf-8",
        )
        helper = self.exp_dir / "helper.py"
        helper.write_text("raise SystemExit(99)\n", encoding="utf-8")

        code_pass, out_pass, _ = run_cli(
            ["--root", str(self.root), "--run-verifiers", "--json", "experiments/demo-bound"]
        )
        self.assertEqual(code_pass, 0, out_pass)
        self.assertIn("python_verifiers", json.loads(out_pass)["checks_run"])

        failing = self.exp_dir / "independent_check.py"
        failing.write_text("raise RuntimeError('certificate mismatch')\n", encoding="utf-8")
        code_fail, out_fail, _ = run_cli(
            ["--root", str(self.root), "--run-verifiers", "--json", "experiments/demo-bound"]
        )
        self.assertEqual(code_fail, 1)
        fail_findings = json.loads(out_fail)["findings"]
        self.assertEqual(len(fail_findings), 1)
        self.assertEqual(fail_findings[0]["check"], "python_verifiers")
        self.assertIn("certificate mismatch", fail_findings[0]["message"])

        failing.unlink()
        slow = self.exp_dir / "check_slow.py"
        slow.write_text("import time\ntime.sleep(5)\n", encoding="utf-8")
        code_to, out_to, _ = run_cli(
            [
                "--root",
                str(self.root),
                "--run-verifiers",
                "--verifier-timeout",
                "1",
                "--json",
                "experiments/demo-bound",
            ]
        )
        self.assertEqual(code_to, 1)
        self.assertIn("timed out", json.loads(out_to)["findings"][0]["message"])

    def test_frontier_auto_runs_and_respects_skip_flag(self) -> None:
        fm = self.root / "frontier"
        fm.mkdir()
        (fm / "curated.csv").write_text("id,title\nx,Example\n", encoding="utf-8")
        (fm / "audit_curated.py").write_text("import sys\nsys.exit(1)\n", encoding="utf-8")
        (fm / "test_evidence.py").write_text(
            "import unittest\nclass T(unittest.TestCase):\n    def test_ok(self): pass\n",
            encoding="utf-8",
        )

        code_fail, out_fail, _ = run_cli(["--root", str(self.root), "--json", "frontier/curated.csv"])
        self.assertEqual(code_fail, 1)
        payload = json.loads(out_fail)
        self.assertIn("frontier", payload["checks_run"])
        self.assertEqual(payload["findings"][0]["check"], "frontier")

        code_skip, out_skip, _ = run_cli(
            ["--root", str(self.root), "--skip-frontier", "--json", "frontier/curated.csv"]
        )
        self.assertEqual(code_skip, 0)
        self.assertNotIn("frontier", json.loads(out_skip)["checks_run"])

        (fm / "audit_curated.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
        code_ok, out_ok, _ = run_cli(["--root", str(self.root), "--json", "frontier/curated.csv"])
        self.assertEqual(code_ok, 0, out_ok)
        self.assertIn("frontier", json.loads(out_ok)["checks_run"])


class GitDiffAndCliTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        subprocess.run(["git", "init"], cwd=self.root, check=True, capture_output=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "Test User"], cwd=self.root, check=True)

        exp = self.root / "experiments" / "tracked-exp"
        exp.mkdir(parents=True)
        (exp / "prior-work.md").write_text(make_prior_work_markdown(), encoding="utf-8")
        (exp / "verify.py").write_text("print('ok')\n", encoding="utf-8")
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "Initial"], cwd=self.root, check=True, capture_output=True)

    def test_diff_resolves_modified_and_untracked_files_and_owning_experiments(self) -> None:
        (self.root / "experiments" / "tracked-exp" / "verify.py").write_text(
            "assert 1 == 1\n", encoding="utf-8"
        )
        untracked = self.root / "experiments" / "new-exp"
        untracked.mkdir(parents=True)
        (untracked / "notes.md").write_text("draft\n", encoding="utf-8")

        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        checks_by_path = {(f["check"], f["path"]) for f in payload["findings"]}
        self.assertIn(("verifier_asserts", "experiments/tracked-exp/verify.py"), checks_by_path)
        self.assertIn(("prior_work", "experiments/new-exp/prior-work.md"), checks_by_path)

    def test_exits_with_code_2_when_no_targets_or_clean_diff(self) -> None:
        code_none, _, _ = run_cli(["--root", str(self.root)])
        self.assertEqual(code_none, 2)

        code_clean, _, _ = run_cli(["--root", str(self.root), "--diff", "HEAD"])
        self.assertEqual(code_clean, 2)

        code_missing, _, _ = run_cli(["--root", str(self.root), "does-not-exist.py"])
        self.assertEqual(code_missing, 2)


class OptionalVerifierDependencyTest(unittest.TestCase):
    def test_optional_missing_package_warns_while_broken_local_import_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "experiments" / "sample-opt"
            exp.mkdir(parents=True)
            (exp / "README.md").write_text("# Sample\n", encoding="utf-8")
            (exp / "prior-work.md").write_text(make_prior_work_markdown(), encoding="utf-8")
            verifier = exp / "verify_sample.py"
            verifier.write_text("import flint\n", encoding="utf-8")

            code_opt, out_opt, err_opt = run_cli(
                ["--root", str(root), "--run-verifiers", "--json", "experiments/sample-opt"]
            )
            self.assertEqual(code_opt, 0, err_opt + out_opt)
            payload_opt = json.loads(out_opt)
            self.assertEqual(payload_opt["error_count"], 0)
            self.assertEqual(payload_opt["warning_count"], 1)
            self.assertEqual(payload_opt["findings"][0]["check"], "python_verifiers")

            verifier.write_text("import nonexistent_local_helper_xyz\n", encoding="utf-8")
            code_bad, out_bad, _ = run_cli(
                ["--root", str(root), "--run-verifiers", "--json", "experiments/sample-opt"]
            )
            self.assertEqual(code_bad, 1)
            payload_bad = json.loads(out_bad)
            self.assertEqual(payload_bad["error_count"], 1)


class TruthMinesCatalogTest(unittest.TestCase):
    def test_detects_missing_imports_catalog_rows_and_count_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg_a = root / "TruthMines" / "AlphaPkg"
            pkg_b = root / "TruthMines" / "BetaPkg"
            core = root / "TruthMines" / "Core"
            for d in (pkg_a, pkg_b, core):
                d.mkdir(parents=True)
            (pkg_a / "Main.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (pkg_b / "Main.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            (core / "Helper.lean").write_text("theorem c : True := trivial\n", encoding="utf-8")

            # Missing BetaPkg from TruthMines.lean and TruthMines/README.md, stale count in both READMEs.
            (root / "TruthMines.lean").write_text("import TruthMines.AlphaPkg.Main\n", encoding="utf-8")
            (root / "TruthMines" / "README.md").write_text(
                "# TruthMines\n\n## All packages (1)\n\n| Package | Summary |\n| --- | --- |\n"
                "| [AlphaPkg](AlphaPkg/Main.lean) | Alpha |\n",
                encoding="utf-8",
            )
            (root / "README.md").write_text(
                "Browse all 1 Lean 4 packages in [TruthMines/README.md](TruthMines/README.md).\n",
                encoding="utf-8",
            )

            findings = cs.check_truthmines_catalog(root, [pkg_b / "Main.lean"])
            paths_msgs = [(f.path, f.message) for f in findings]
            self.assertEqual(len(findings), 4, paths_msgs)
            self.assertTrue(any(p == "TruthMines.lean" and "BetaPkg" in m for p, m in paths_msgs))
            self.assertTrue(any(p == "TruthMines/README.md" and "BetaPkg" in m for p, m in paths_msgs))
            self.assertTrue(any(p == "TruthMines/README.md" and "All packages (2)" in m for p, m in paths_msgs))
            self.assertTrue(any(p == "README.md" and "2 Lean 4 packages" in m for p, m in paths_msgs))

            # Fixing imports, catalog row, and counts clears every finding.
            (root / "TruthMines.lean").write_text(
                "import TruthMines.AlphaPkg.Main\nimport TruthMines.BetaPkg.Main\n",
                encoding="utf-8",
            )
            (root / "TruthMines" / "README.md").write_text(
                "# TruthMines\n\n## All packages (2)\n\n| Package | Summary |\n| --- | --- |\n"
                "| [AlphaPkg](AlphaPkg/Main.lean) | Alpha |\n"
                "| [BetaPkg](BetaPkg/Main.lean) | Beta |\n",
                encoding="utf-8",
            )
            (root / "README.md").write_text(
                "Browse all 2 Lean 4 packages in [TruthMines/README.md](TruthMines/README.md).\n",
                encoding="utf-8",
            )
            self.assertEqual(cs.check_truthmines_catalog(root, [pkg_b / "Main.lean"]), [])


class TruthMinesCoreReuseTest(unittest.TestCase):
    def test_flags_unused_and_single_package_core_modules_and_tracks_transitive_reuse(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            core = root / "TruthMines" / "Core"
            pkg_a = root / "TruthMines" / "AlphaPkg"
            pkg_b = root / "TruthMines" / "BetaPkg"
            for d in (core, pkg_a, pkg_b):
                d.mkdir(parents=True)

            unused = core / "Unused.lean"
            single = core / "Single.lean"
            base = core / "Base.lean"
            mid = core / "Mid.lean"

            unused.write_text("theorem u : True := trivial\n", encoding="utf-8")
            single.write_text("theorem s : True := trivial\n", encoding="utf-8")
            base.write_text("theorem b : True := trivial\n", encoding="utf-8")
            mid.write_text("public import TruthMines.Core.Base\ntheorem m : True := trivial\n", encoding="utf-8")

            # Commented import must not count as reuse.
            (pkg_a / "Main.lean").write_text(
                "-- import TruthMines.Core.Unused\n"
                "public import TruthMines.Core.Single\n"
                "import TruthMines.Core.Mid\n"
                "theorem a : True := trivial\n",
                encoding="utf-8",
            )
            (pkg_b / "Main.lean").write_text(
                "import TruthMines.Core.Base\n"
                "theorem bb : True := trivial\n",
                encoding="utf-8",
            )

            # Unused -> error; Single -> warning; Base (via Mid->AlphaPkg and direct BetaPkg) -> clean.
            findings = cs.check_truthmines_core_reuse(root, [unused, single, base, mid])
            by_path = {f.path: f for f in findings}

            self.assertIn("TruthMines/Core/Unused.lean", by_path)
            self.assertEqual(by_path["TruthMines/Core/Unused.lean"].severity, "error")

            self.assertIn("TruthMines/Core/Single.lean", by_path)
            self.assertEqual(by_path["TruthMines/Core/Single.lean"].severity, "warning")
            self.assertIn("AlphaPkg", by_path["TruthMines/Core/Single.lean"].message)

            self.assertIn("TruthMines/Core/Mid.lean", by_path)
            self.assertEqual(by_path["TruthMines/Core/Mid.lean"].severity, "warning")

            self.assertNotIn("TruthMines/Core/Base.lean", by_path)

            # Untouched Core modules are not scanned when only a non-Core file is targeted.
            self.assertEqual(cs.check_truthmines_core_reuse(root, [pkg_a / "Main.lean"]), [])


if __name__ == "__main__":
    unittest.main()
