import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_submission as cs  # noqa: E402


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

    def test_scans_large_single_line_json_past_two_mib_and_across_chunk_boundaries(self) -> None:
        # Place secrets across the 1 MiB and 2 MiB byte offsets and beyond 2.2 MiB on one line.
        one_mib = 1024 * 1024
        tok_1m = "ghp_" + "A1b2C3d4E5f6G7h8I9j0K1l2"
        path_2m = "/" + "home" + "/alice/private/file.json"
        url_tail = "http://10." + "20.30.40:9000/api"
        cred_tail = "Api_" + 'Key = "SecretValue123456789"'
        extra_tail = "custom-large-deny-token"

        prefix = '{"blob":"'
        pad1 = "a" * (one_mib - len(prefix) - (len(tok_1m) // 2) - 1) + " "
        chunk1 = prefix + pad1 + tok_1m + " "
        pad2 = "b" * (2 * one_mib - len(chunk1) - (len(path_2m) // 2) - 1) + " "
        chunk2 = chunk1 + pad2 + path_2m + " "
        tail = "c" * 250_000 + f" {url_tail} {cred_tail} {extra_tail}" + '"}'
        content = chunk2 + tail
        self.assertGreater(len(content.encode("utf-8")), 2 * one_mib + 200_000)

        large_json = self.root / "large_cert.json"
        large_json.write_text(content, encoding="utf-8")

        findings = cs.check_privacy(
            self.root,
            [large_json],
            extra_patterns=(re.compile(r"custom-large-deny-token"),),
        )
        rules = [f.message.split("]", 1)[0].lstrip("[") for f in findings]
        self.assertEqual(
            sorted(rules),
            ["extra_deny_1", "github_token", "inline_credential", "raw_ipv4", "unix_home_path"],
        )
        self.assertTrue(all(f.line == 1 for f in findings))

    def test_scans_large_multiline_file_with_accurate_lines_and_skips_large_binary(self) -> None:
        # 30,000 lines of 80 chars ~= 2.4 MiB with hits before 1 MiB, near 1 MiB, and past 2 MiB.
        filler_line = ("x" * 79) + "\n"
        lines = [filler_line] * 30_000
        lines[9] = "prefix " + "AKIA" + "0123456789ABCDEF\n"  # line 10
        lines[13_106] = "ssh ops@" + "198.51.101.9\n"  # line 13107 (~1 MiB boundary)
        lines[27_500] = "API_\u212aEY = " + '"SecretValue123456789"\n'  # line 27501 (> 2 MiB, Unicode K)
        lines[29_000] = "internal-host-large-99\n"  # line 29001 (> 2 MiB, extra deny)

        large_log = self.root / "large_notes.txt"
        large_log.write_text("".join(lines), encoding="utf-8")
        self.assertGreater(large_log.stat().st_size, 2 * 1024 * 1024)

        # Binary file > 2 MiB whose invalid UTF-8 bytes appear only near the end after an early hit.
        large_bin = self.root / "large_binary.txt"
        early_hit = ("/" + "home" + "/alice/secret\n").encode("utf-8")
        large_bin.write_bytes(early_hit + (b"z" * (2 * 1024 * 1024 + 4096)) + b"\xff\xfe\x00")

        findings = cs.check_privacy(
            self.root,
            [large_log, large_bin],
            extra_patterns=(re.compile(r"internal-host-large-\d+"),),
        )
        observed = [(f.path, f.line, f.message.split("]", 1)[0].lstrip("[")) for f in findings]
        self.assertEqual(
            observed,
            [
                ("large_notes.txt", 10, "aws_access_key"),
                ("large_notes.txt", 13_107, "raw_ipv4"),
                ("large_notes.txt", 27_501, "inline_credential"),
                ("large_notes.txt", 29_001, "extra_deny_1"),
            ],
        )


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
        tool_lean.write_text(
            "import TruthMines.DoesNotExist\nimport Mathlib\n-- warn.sorry guard_msgs skipKernelTC\nsorry\n",
            encoding="utf-8",
        )

        self.assertEqual(cs.check_lean_static(root, [tool_lean]), [])

    def test_detects_missing_and_malformed_local_truthmines_imports_direct_and_transitive(self) -> None:
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        pkg_dir = root / "TruthMines" / "Pkg"
        pkg_dir.mkdir(parents=True)

        existing = pkg_dir / "Existing.lean"
        existing.write_text("theorem helper : True := trivial\n", encoding="utf-8")

        good = pkg_dir / "Good.lean"
        good.write_text(
            "module\n"
            "-- import TruthMines.Pkg.CommentedOut\n"
            "/- outer /- nested import TruthMines.Pkg.NestedComment -/ -/\n"
            "public import TruthMines.Pkg.Existing\n"
            "import Mathlib.Data.Real.Basic\n"
            'def note : String := "import TruthMines.Pkg.InString"\n'
            "theorem ok : True := helper\n",
            encoding="utf-8",
        )
        self.assertEqual(cs.check_lean_static(root, [good]), [])

        direct_bad = pkg_dir / "DirectBad.lean"
        direct_bad.write_text(
            "module\n"
            "public import TruthMines.Pkg.Existing\n"
            "public import TruthMines.Pkg.MissingDirect\n"
            "import all TruthMines.Pkg.MissingAll\n"
            "import TruthMines..Malformed\n"
            "import TruthMines\n"
            "theorem body : True := trivial\n"
            "-- body line below is not a header\n"
            "import TruthMines.Pkg.AfterBody\n",
            encoding="utf-8",
        )
        direct_findings = cs.check_lean_static(root, [direct_bad])
        self.assertEqual(
            [(f.path, f.line) for f in direct_findings],
            [
                ("TruthMines/Pkg/DirectBad.lean", 3),
                ("TruthMines/Pkg/DirectBad.lean", 4),
                ("TruthMines/Pkg/DirectBad.lean", 5),
                ("TruthMines/Pkg/DirectBad.lean", 6),
            ],
        )
        self.assertIn("TruthMines/Pkg/MissingDirect.lean", direct_findings[0].message)
        self.assertIn("TruthMines/Pkg/MissingAll.lean", direct_findings[1].message)
        self.assertIn("Malformed local import", direct_findings[2].message)
        self.assertIn("TruthMines.lean", direct_findings[3].message)

        # Transitive check: Mid.lean imports a missing module; checking only Entry.lean catches it.
        mid = pkg_dir / "Mid.lean"
        mid.write_text(
            "import TruthMines.Pkg.Existing\n"
            "import TruthMines.Pkg.MissingTransitive\n"
            "theorem mid_ok : True := helper\n",
            encoding="utf-8",
        )
        entry = pkg_dir / "Entry.lean"
        entry.write_text(
            "import TruthMines.Pkg.Mid\n"
            "theorem entry_ok : True := mid_ok\n",
            encoding="utf-8",
        )
        code, out, err = run_cli(["--root", str(root), "--json", "TruthMines/Pkg/Entry.lean"])
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        self.assertFalse(payload["passed"])
        self.assertEqual(
            [(f["check"], f["path"], f["line"]) for f in payload["findings"]],
            [("lean_static", "TruthMines/Pkg/Mid.lean", 2)],
        )
        self.assertIn("TruthMines/Pkg/MissingTransitive.lean", payload["findings"][0]["message"])


class OpenQuestionsAndVerifiersIntegrationTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.exp_dir = self.root / "experiments" / "demo-bound"
        self.exp_dir.mkdir(parents=True)

    def test_checks_open_question_search_keys_on_lean_targets(self) -> None:
        lean_file = self.root / "TruthMines" / "Sample" / "Questions.lean"
        lean_file.parent.mkdir(parents=True)
        lean_file.write_text("@[open_question]\ndef Q : Prop := True\n", encoding="utf-8")

        code, out, _ = run_cli(["--root", str(self.root), "--json", "TruthMines/Sample/Questions.lean"])
        self.assertEqual(code, 1)
        payload = json.loads(out)
        self.assertEqual([f["check"] for f in payload["findings"]], ["open_questions"])
        self.assertIn("search_keys", payload["findings"][0]["message"])

        lean_file.write_text(
            '@[open_question, search_keys "sample source"]\ndef Q : Prop := True\n',
            encoding="utf-8",
        )
        code_ok, out_ok, _ = run_cli(
            ["--root", str(self.root), "--json", "TruthMines/Sample/Questions.lean"]
        )
        self.assertEqual(code_ok, 0, out_ok)
        self.assertTrue(json.loads(out_ok)["passed"])

    def test_run_verifiers_executes_under_dash_O_and_catches_failures_and_timeouts(self) -> None:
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
        (exp / "verify.py").write_text("print('ok')\n", encoding="utf-8")
        sibling = self.root / "experiments" / "sibling-exp"
        sibling.mkdir(parents=True)
        (sibling / "data.txt").write_text("v1\n", encoding="utf-8")
        (sibling / "verify_sibling.py").write_text(
            "raise RuntimeError('sibling failure')\n", encoding="utf-8"
        )
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "Initial"], cwd=self.root, check=True, capture_output=True)

    def test_diff_resolves_modified_and_untracked_files_and_owning_experiments(self) -> None:
        (self.root / "experiments" / "tracked-exp" / "verify.py").write_text(
            "assert 1 == 1\n", encoding="utf-8"
        )
        (self.root / "experiments" / "sibling-exp" / "data.txt").write_text(
            "v2\n", encoding="utf-8"
        )
        untracked = self.root / "experiments" / "new-exp"
        untracked.mkdir(parents=True)
        (untracked / "verify_new.py").write_text(
            "raise RuntimeError('untracked failure')\n", encoding="utf-8"
        )

        code, out, err = run_cli(
            ["--root", str(self.root), "--diff", "HEAD", "--run-verifiers", "--json"]
        )
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        checks_by_path = {(f["check"], f["path"]) for f in payload["findings"]}
        self.assertIn(("verifier_asserts", "experiments/tracked-exp/verify.py"), checks_by_path)
        self.assertIn(("python_verifiers", "experiments/sibling-exp/verify_sibling.py"), checks_by_path)
        self.assertIn(("python_verifiers", "experiments/new-exp/verify_new.py"), checks_by_path)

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


if __name__ == "__main__":
    unittest.main()
