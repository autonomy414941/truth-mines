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
        self.cert_dir = self.root / "certificates" / "sample-cert"
        self.cert_dir.mkdir(parents=True)

    def test_flags_asserts_in_certificate_verifiers_and_ignores_tests_and_tools(self) -> None:
        verifier = self.cert_dir / "verify_result.py"
        verifier.write_text(
            "def check(x):\n"
            "    assert x > 0\n"
            "    if x == 1:\n"
            "        assert x != 2\n",
            encoding="utf-8",
        )
        nested = self.cert_dir / "independent" / "check_dual.py"
        nested.parent.mkdir()
        nested.write_text("assert True\n", encoding="utf-8")

        test_a = self.cert_dir / "test_verify.py"
        test_a.write_text("assert True\n", encoding="utf-8")
        test_b = self.cert_dir / "verify_test.py"
        test_b.write_text("assert True\n", encoding="utf-8")
        conftest = self.cert_dir / "conftest.py"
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
                ("certificates/sample-cert/verify_result.py", 2),
                ("certificates/sample-cert/verify_result.py", 4),
                ("certificates/sample-cert/independent/check_dual.py", 1),
            ],
        )
        self.assertIn("RuntimeError", findings[0].message)
        self.assertIn("-O", findings[0].message)

    def test_reports_syntax_error_in_certificate_script(self) -> None:
        broken = self.cert_dir / "verify_broken.py"
        broken.write_text("def broken(:\n    pass\n", encoding="utf-8")

        findings = cs.check_verifier_asserts(self.root, [broken])
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].check, "verifier_asserts")
        self.assertEqual(findings[0].path, "certificates/sample-cert/verify_broken.py")


class LratCheckerPolicyTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.cert_dir = self.root / "certificates" / "sat-cert"
        self.cert_dir.mkdir(parents=True)

    def test_rejects_unsound_lrat_check_and_allows_comments_docstrings_and_cake_lpr(self) -> None:
        bad_sh = self.cert_dir / "certify_bad.sh"
        bad_sh.write_text(
            "#!/bin/bash\n"
            "# Replaces lrat-check and c VERIFIED\n"
            '"$LRAT_CHECK" a.cnf a.lrat > out.log\n'
            "grep -c '^c VERIFIED' out.log\n",
            encoding="utf-8",
        )
        good_sh = self.cert_dir / "certify_good.sh"
        good_sh.write_text(
            "#!/bin/bash\n"
            "# Replaced drat-trim lrat-check (c VERIFIED) with cake_lpr\n"
            '"$CAKE_LPR" a.cnf a.lrat > out.log  # replaces lrat-check\n'
            "grep -cx 's VERIFIED UNSAT' out.log\n",
            encoding="utf-8",
        )
        bad_py = self.cert_dir / "certify_bad.py"
        bad_py.write_text(
            '"""Historical note: formerly called lrat-check and checked c VERIFIED."""\n'
            "import subprocess\n"
            "# comment mentioning lrat-check and LRAT_CHECK\n"
            'proc = subprocess.run(["lrat-check", "a.cnf", "a.lrat"], text=True)\n'
            'ok = "c VERIFIED" in proc.stdout\n',
            encoding="utf-8",
        )
        good_py = self.cert_dir / "certify_good.py"
        good_py.write_text(
            '"""Uses cake_lpr instead of lrat-check."""\n'
            "import subprocess\n"
            'proc = subprocess.run(["cake_lpr", "a.cnf", "a.lrat"], text=True)\n'
            'ok = "s VERIFIED UNSAT" in proc.stdout.splitlines()\n',
            encoding="utf-8",
        )
        test_py = self.cert_dir / "test_lrat.py"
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
                ("certificates/sat-cert/certify_bad.sh", 3),
                ("certificates/sat-cert/certify_bad.sh", 4),
                ("certificates/sat-cert/certify_bad.py", 4),
                ("certificates/sat-cert/certify_bad.py", 5),
            ],
        )
        self.assertTrue(all(f.check == "lrat_checker" and f.severity == "error" for f in findings))
        self.assertIn("cake_lpr", findings[0].message)
        self.assertIn("s VERIFIED UNSAT", findings[0].message)
        self.assertIn("drat-trim#42", findings[0].message)


class LeanStaticCheckTest(unittest.TestCase):
    def test_strips_nested_comments_strings_and_char_literals_preserving_lines(self) -> None:
        source = (
            "module\n"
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
        self.assertEqual(cs.check_lean_static_text(source, "TruthMines/Results/Demo/Basic.lean"), [])

    def test_detects_broad_imports_sorry_native_decide_axiom_and_suppression_directives(self) -> None:
        source = (
            "module\n"
            "import Mathlib\n"
            "import FormalConjecturesUtil\n"
            "-- set_option warn . sorry false\n"
            'def msg := "guard_msgs"\n'
            "/- debug.skipKernelTC -/\n"
            "private axiom fake_ax : False\n"
            "theorem t1 : True := by sorry\n"
            "theorem t2 : 1 = 1 := by native_decide\n"
        )
        findings = cs.check_lean_static_text(source, "TruthMines/Results/Bad/Proof.lean")
        by_line = {(f.line, f.message) for f in findings}

        self.assertTrue(any(line == 2 and "Mathlib" in msg for line, msg in by_line))
        self.assertTrue(any(line == 3 and "FormalConjecturesUtil" in msg for line, msg in by_line))
        self.assertTrue(any(line == 4 and "warn.sorry" in msg for line, msg in by_line))
        self.assertTrue(any(line == 5 and "guard_msgs" in msg for line, msg in by_line))
        self.assertTrue(any(line == 6 and "skipKernelTC" in msg for line, msg in by_line))
        self.assertTrue(any(line == 7 and "axiom" in msg for line, msg in by_line))
        self.assertTrue(any(line == 8 and "sorry" in msg for line, msg in by_line))
        self.assertTrue(any(line == 9 and "native_decide" in msg for line, msg in by_line))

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
        pkg_dir = root / "TruthMines" / "Results" / "Pkg"
        pkg_dir.mkdir(parents=True)

        (pkg_dir / "Statement.lean").write_text(
            "module\n@[expose] public section\nnamespace TruthMines.Results.Pkg\n"
            "def Claim.c : Prop := True\nend TruthMines.Results.Pkg\n",
            encoding="utf-8",
        )
        (pkg_dir / "Solution.lean").write_text(
            "module\npublic import TruthMines.Results.Pkg.Statement\nnamespace TruthMines.Results.Pkg\n"
            "public theorem c : Claim.c := trivial\nend TruthMines.Results.Pkg\n",
            encoding="utf-8",
        )
        existing = pkg_dir / "Existing.lean"
        existing.write_text("module\npublic theorem helper : True := trivial\n", encoding="utf-8")

        good = pkg_dir / "Good.lean"
        good.write_text(
            "module\n"
            "-- import TruthMines.Results.Pkg.CommentedOut\n"
            "/- outer /- nested import TruthMines.Results.Pkg.NestedComment -/ -/\n"
            "public import TruthMines.Results.Pkg.Existing\n"
            "import Mathlib.Data.Real.Basic\n"
            'def note : String := "import TruthMines.Results.Pkg.InString"\n'
            "theorem ok : True := helper\n",
            encoding="utf-8",
        )
        self.assertEqual(cs.check_lean_static(root, [good]), [])

        direct_bad = pkg_dir / "DirectBad.lean"
        direct_bad.write_text(
            "module\n"
            "public import TruthMines.Results.Pkg.Existing\n"
            "public import TruthMines.Results.Pkg.MissingDirect\n"
            "import all TruthMines.Results.Pkg.MissingAll\n"
            "import TruthMines..Malformed\n"
            "import TruthMines\n"
            "theorem body : True := trivial\n"
            "-- body line below is not a header\n"
            "import TruthMines.Results.Pkg.AfterBody\n",
            encoding="utf-8",
        )
        direct_findings = cs.check_lean_static(root, [direct_bad])
        self.assertEqual(
            [(f.path, f.line) for f in direct_findings],
            [
                ("TruthMines/Results/Pkg/DirectBad.lean", 3),
                ("TruthMines/Results/Pkg/DirectBad.lean", 4),
                ("TruthMines/Results/Pkg/DirectBad.lean", 5),
                ("TruthMines/Results/Pkg/DirectBad.lean", 6),
            ],
        )
        self.assertIn("TruthMines/Results/Pkg/MissingDirect.lean", direct_findings[0].message)
        self.assertIn("TruthMines/Results/Pkg/MissingAll.lean", direct_findings[1].message)
        self.assertIn("Malformed local import", direct_findings[2].message)
        self.assertIn("TruthMines.lean", direct_findings[3].message)

        # Transitive check: Mid.lean imports a missing module; checking only Entry.lean catches it.
        mid = pkg_dir / "Mid.lean"
        mid.write_text(
            "module\n"
            "import TruthMines.Results.Pkg.Existing\n"
            "import TruthMines.Results.Pkg.MissingTransitive\n"
            "theorem mid_ok : True := helper\n",
            encoding="utf-8",
        )
        entry = pkg_dir / "Entry.lean"
        entry.write_text(
            "module\n"
            "import TruthMines.Results.Pkg.Mid\n"
            "theorem entry_ok : True := mid_ok\n",
            encoding="utf-8",
        )
        code, out, err = run_cli(["--root", str(root), "--json", "TruthMines/Results/Pkg/Entry.lean"])
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        self.assertFalse(payload["passed"])
        self.assertEqual(
            [(f["check"], f["path"], f["line"]) for f in payload["findings"]],
            [("lean_static", "TruthMines/Results/Pkg/Mid.lean", 3)],
        )
        self.assertIn("TruthMines/Results/Pkg/MissingTransitive.lean", payload["findings"][0]["message"])

    def test_detects_print_axioms_and_ignores_comments_or_strings(self) -> None:
        clean = (
            "module\n"
            "import Mathlib.Data.Real.Basic\n"
            "-- #print axioms commentedOut\n"
            "/- #print axioms inBlockComment -/\n"
            'def note : String := "#print axioms inString"\n'
            "theorem ok : True := trivial\n"
        )
        self.assertEqual(cs.check_lean_static_text(clean, "TruthMines/Results/Demo/Clean.lean"), [])

        noisy = (
            "module\n"
            "import Mathlib.Data.Real.Basic\n"
            "theorem ok : True := trivial\n"
            "  #print axioms ok\n"
        )
        findings = cs.check_lean_static_text(noisy, "TruthMines/Results/Demo/Noisy.lean")
        self.assertEqual([(f.line, f.severity) for f in findings], [(4, "error")])
        self.assertIn("#print axioms", findings[0].message)

    def test_enforces_core_layout_module_header_and_no_upward_imports(self) -> None:
        good_core = (
            "/- SPDX-License-Identifier: MIT -/\n"
            "module\n"
            "public import TruthMines.Core.Algebra.Helper\n"
            "public import Mathlib.Data.Real.Basic\n"
            "theorem core_ok : True := trivial\n"
        )
        self.assertEqual(cs.check_lean_static_text(good_core, "TruthMines/Core/Algebra/Good.lean"), [])

        prelude_core = (
            "prelude\n"
            "module\n"
            "theorem ok : True := True.intro\n"
        )
        self.assertEqual(cs.check_lean_static_text(prelude_core, "TruthMines/Core/Verification/Pre.lean"), [])

        root_core = (
            "module\n"
            "theorem root_bad : True := trivial\n"
        )
        root_findings = cs.check_lean_static_text(root_core, "TruthMines/Core/RootFile.lean")
        self.assertEqual([(f.line, f.severity) for f in root_findings], [(1, "error")])
        self.assertIn("Root-level Lean module", root_findings[0].message)

        no_module = (
            "-- module\n"
            "import Mathlib.Data.Real.Basic\n"
            "module\n"
            "theorem missing_hdr : True := trivial\n"
        )
        mod_findings = cs.check_lean_static_text(no_module, "TruthMines/Core/Algebra/NoModule.lean")
        self.assertEqual([(f.line, f.severity) for f in mod_findings], [(1, "error")])
        self.assertIn("`module` header", mod_findings[0].message)

        upward = (
            "module\n"
            "public import TruthMines.Core.Algebra.Helper\n"
            "public import TruthMines.SomeProblem.Main\n"
            "import TruthMines\n"
            "theorem bad : True := trivial\n"
        )
        upward_findings = cs.check_lean_static_text(upward, "TruthMines/Core/Algebra/Upward.lean")
        self.assertEqual([(f.line, f.severity) for f in upward_findings], [(3, "error"), (4, "error")])
        self.assertIn("TruthMines.SomeProblem.Main", upward_findings[0].message)
        self.assertIn("Upward import `TruthMines`", upward_findings[1].message)

        # Results proof files with `module` may import both Results and Core modules.
        results_proof = (
            "module\n"
            "import TruthMines.Results.Demo.Helper\n"
            "import TruthMines.Core.Algebra.Helper\n"
            "theorem demo_ok : True := trivial\n"
        )
        self.assertEqual(cs.check_lean_static_text(results_proof, "TruthMines/Results/Demo/Basic.lean"), [])

    def test_enforces_core_subject_allowlist_and_namespace_rules(self) -> None:
        rogue = (
            "module\n"
            "namespace TruthMines.Core.Physics.Demo\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Physics.Demo\n"
        )
        rogue_findings = cs.check_lean_static_text(rogue, "TruthMines/Core/Physics/Demo.lean")
        self.assertEqual([(f.line, f.severity) for f in rogue_findings], [(1, "error")])
        self.assertIn("Unapproved `TruthMines/Core/` subject directory `Physics`", rogue_findings[0].message)

        non_math_container = (
            "module\n"
            "namespace TruthMines.Core.Data.Demo\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Data.Demo\n"
        )
        non_math_findings = cs.check_lean_static_text(non_math_container, "TruthMines/Core/Data/Demo.lean")
        self.assertEqual([(f.line, f.severity) for f in non_math_findings], [(1, "error")])
        self.assertIn("Unapproved `TruthMines/Core/` subject directory `Data`", non_math_findings[0].message)

        self.assertTrue(
            {"AlgebraicGeometry", "Dynamics", "Topology", "OperatorTheory"}.issubset(cs.CORE_SUBJECT_DIRS)
        )
        self.assertEqual(len(cs.CORE_SUBJECT_DIRS), 30)

        # Every approved subject directory passes the subject allowlist check.
        for subject in sorted(cs.CORE_SUBJECT_DIRS):
            sample = (
                "module\n"
                f"namespace TruthMines.Core.{subject}.Sample\n"
                "theorem ok : True := trivial\n"
                f"end TruthMines.Core.{subject}.Sample\n"
            )
            self.assertEqual(
                cs.check_lean_static_text(
                    sample,
                    f"TruthMines/Core/{subject}/Sample.lean",
                    require_subject_namespace=True,
                ),
                [],
            )

        # Exact subject namespace, sub-namespace, stacked namespaces, and barrel files pass.
        exact_ns = (
            "module\n"
            "namespace TruthMines.Core.Analysis\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Analysis\n"
        )
        self.assertEqual(
            cs.check_lean_static_text(
                exact_ns,
                "TruthMines/Core/Analysis/Exact.lean",
                require_subject_namespace=True,
            ),
            [],
        )

        stacked_ns = (
            "module\n"
            "namespace TruthMines\n"
            "open Real\n"
            "namespace Core.Analysis.ODE\n"
            "theorem ok : True := trivial\n"
            "end Core.Analysis.ODE\n"
            "end TruthMines\n"
        )
        self.assertEqual(
            cs.check_lean_static_text(
                stacked_ns,
                "TruthMines/Core/Analysis/ODE/Stacked.lean",
                require_subject_namespace=True,
            ),
            [],
        )

        barrel = (
            "module\n"
            "public import Mathlib.Data.Real.Basic\n"
        )
        self.assertEqual(
            cs.check_lean_static_text(
                barrel,
                "TruthMines/Core/Analysis/Barrel.lean",
                require_subject_namespace=True,
            ),
            [],
        )

        # Mismatched namespace fails only when `require_subject_namespace=True`.
        mismatched = (
            "module\n"
            "-- namespace TruthMines.Core.MeasureTheory.Commented\n"
            "namespace HaarAverage\n"
            "theorem ok : True := trivial\n"
            "end HaarAverage\n"
        )
        self.assertEqual(
            cs.check_lean_static_text(mismatched, "TruthMines/Core/MeasureTheory/HaarAverage.lean"),
            [],
        )
        ns_findings = cs.check_lean_static_text(
            mismatched,
            "TruthMines/Core/MeasureTheory/HaarAverage.lean",
            require_subject_namespace=True,
        )
        self.assertEqual([(f.line, f.severity) for f in ns_findings], [(3, "error")])
        self.assertIn("`HaarAverage`", ns_findings[0].message)
        self.assertIn("`TruthMines.Core.MeasureTheory`", ns_findings[0].message)

        # Prefix collision like `TruthMines.Core.AnalysisExtra` must be rejected unconditionally
        # (and emit a single finding without duplicates when `require_subject_namespace=True`).
        prefix_collision = (
            "module\n"
            "namespace TruthMines.Core.AnalysisExtra\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.AnalysisExtra\n"
        )
        for req_new in (False, True):
            collision_findings = cs.check_lean_static_text(
                prefix_collision,
                "TruthMines/Core/Analysis/Collision.lean",
                require_subject_namespace=req_new,
            )
            self.assertEqual([(f.line, f.severity) for f in collision_findings], [(2, "error")])

        # Any `TruthMines` / `TruthMines.*` namespace outside `TruthMines.Core.<Subject>` is
        # rejected even on existing/modified files (`require_subject_namespace=False`).
        bad_tm_cases = [
            ("TruthMines/Core/Analysis/FlatCore.lean", "namespace TruthMines.Core", "`TruthMines.Core`"),
            (
                "TruthMines/Core/Combinatorics/RadoCovering.lean",
                "namespace TruthMines.Core.RadoCovering",
                "`TruthMines.Core.RadoCovering`",
            ),
            ("TruthMines/Core/Analysis/BareRoot.lean", "namespace TruthMines", "`TruthMines`"),
            (
                "TruthMines/Core/Combinatorics/TolerantTverberg.lean",
                "namespace TruthMines.TolerantTverberg",
                "`TruthMines.TolerantTverberg`",
            ),
            (
                "TruthMines/Core/Analysis/Demo.lean",
                "namespace TruthMines.Core.Algebra.Demo",
                "`TruthMines.Core.Algebra.Demo`",
            ),
            (
                "TruthMines/Core/Analysis/RootLegacy.lean",
                "namespace _root_.TruthMines.Legacy",
                "`TruthMines.Legacy`",
            ),
        ]
        for rel_path, ns_decl, expected_token in bad_tm_cases:
            ns_name = ns_decl.split()[1]
            src = f"module\n{ns_decl}\ntheorem bad : True := trivial\nend {ns_name}\n"
            for req_new in (False, True):
                res = cs.check_lean_static_text(src, rel_path, require_subject_namespace=req_new)
                self.assertEqual([(f.line, f.severity) for f in res], [(2, "error")], (rel_path, req_new))
                self.assertIn(expected_token, res[0].message)

        # Stacked invalid `TruthMines` chain is also rejected unconditionally.
        stacked_bad = (
            "module\n"
            "namespace TruthMines\n"
            "open Real\n"
            "namespace Core.Algebra\n"
            "theorem bad : True := trivial\n"
            "end Core.Algebra\n"
            "end TruthMines\n"
        )
        for req_new in (False, True):
            stacked_res = cs.check_lean_static_text(
                stacked_bad,
                "TruthMines/Core/Analysis/StackedBad.lean",
                require_subject_namespace=req_new,
            )
            self.assertEqual([(f.line, f.severity) for f in stacked_res], [(2, "error")])

        # `_root_.TruthMines.Core.<Subject>.*` is valid.
        root_ok = (
            "module\n"
            "namespace _root_.TruthMines.Core.Analysis.Ok\n"
            "theorem ok : True := trivial\n"
            "end _root_.TruthMines.Core.Analysis.Ok\n"
        )
        for req_new in (False, True):
            self.assertEqual(
                cs.check_lean_static_text(
                    root_ok,
                    "TruthMines/Core/Analysis/RootOk.lean",
                    require_subject_namespace=req_new,
                ),
                [],
            )

        # Intentional Mathlib dot-notation extension files pass on modify/sweep (`require_subject_namespace=False`)
        # while still failing strict new-file enforcement (`require_subject_namespace=True`).
        for mathlib_ns in ("Matrix", "AlgebraicGeometry"):
            ext_src = (
                "module\n"
                f"namespace {mathlib_ns}\n"
                "theorem helper : True := trivial\n"
                f"end {mathlib_ns}\n"
            )
            self.assertEqual(
                cs.check_lean_static_text(ext_src, "TruthMines/Core/NumberTheory/Ext.lean"),
                [],
            )
            ext_new = cs.check_lean_static_text(
                ext_src,
                "TruthMines/Core/NumberTheory/Ext.lean",
                require_subject_namespace=True,
            )
            self.assertEqual([(f.line, f.severity) for f in ext_new], [(2, "error")])

        # Dual-namespace files (Mathlib dot-notation first, then `TruthMines.Core.<Subject>.*`)
        # pass on modify/sweep, but regressing the second block is caught at its line.
        dual_ok = (
            "module\n"
            "namespace Matrix\n"
            "theorem helper : True := trivial\n"
            "end Matrix\n"
            "namespace TruthMines.Core.NumberTheory.MatrixApprox\n"
            "theorem main : True := trivial\n"
            "end TruthMines.Core.NumberTheory.MatrixApprox\n"
        )
        self.assertEqual(
            cs.check_lean_static_text(dual_ok, "TruthMines/Core/NumberTheory/MatOp.lean"),
            [],
        )
        dual_bad = (
            "module\n"
            "namespace Matrix\n"
            "theorem helper : True := trivial\n"
            "end Matrix\n"
            "namespace TruthMines.Core.MatrixApprox\n"
            "theorem main : True := trivial\n"
            "end TruthMines.Core.MatrixApprox\n"
        )
        dual_bad_findings = cs.check_lean_static_text(dual_bad, "TruthMines/Core/NumberTheory/MatOp.lean")
        self.assertEqual([(f.line, f.severity) for f in dual_bad_findings], [(5, "error")])
        self.assertIn("`TruthMines.Core.MatrixApprox`", dual_bad_findings[0].message)

        # A regressed second `TruthMines.*` block after a valid subject block is caught unconditionally.
        second_block_bad = (
            "module\n"
            "namespace TruthMines.Core.Analysis.Good\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Analysis.Good\n"
            "namespace TruthMines.Core.Algebra.Bad\n"
            "theorem bad : True := trivial\n"
            "end TruthMines.Core.Algebra.Bad\n"
        )
        for req_new in (False, True):
            second_res = cs.check_lean_static_text(
                second_block_bad,
                "TruthMines/Core/Analysis/SecondBad.lean",
                require_subject_namespace=req_new,
            )
            self.assertEqual([(f.line, f.severity) for f in second_res], [(5, "error")])


class GitDiffAndCliTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        subprocess.run(["git", "init"], cwd=self.root, check=True, capture_output=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "Test User"], cwd=self.root, check=True)

        cert = self.root / "certificates" / "tracked-cert"
        cert.mkdir(parents=True)
        (cert / "verify.py").write_text("print('ok')\n", encoding="utf-8")
        sibling = self.root / "certificates" / "sibling-cert"
        sibling.mkdir(parents=True)
        (sibling / "data.txt").write_text("v1\n", encoding="utf-8")
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "Initial"], cwd=self.root, check=True, capture_output=True)

    def test_diff_resolves_modified_and_untracked_files(self) -> None:
        (self.root / "certificates" / "tracked-cert" / "verify.py").write_text(
            "assert 1 == 1\n", encoding="utf-8"
        )
        (self.root / "certificates" / "sibling-cert" / "data.txt").write_text(
            "path = " + "/" + "home" + "/alice/secret.txt\n", encoding="utf-8"
        )
        untracked = self.root / "certificates" / "new-cert"
        untracked.mkdir(parents=True)
        (untracked / "certify.sh").write_text("lrat-check a.cnf a.lrat\n", encoding="utf-8")

        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1, err)
        payload = json.loads(out)
        self.assertEqual(
            payload["checks_run"],
            ["privacy", "verifier_asserts", "lrat_checker", "lean_static"],
        )
        checks_by_path = {(f["check"], f["path"]) for f in payload["findings"]}
        self.assertIn(("verifier_asserts", "certificates/tracked-cert/verify.py"), checks_by_path)
        self.assertIn(("privacy", "certificates/sibling-cert/data.txt"), checks_by_path)
        self.assertIn(("lrat_checker", "certificates/new-cert/certify.sh"), checks_by_path)

    def test_exits_with_code_2_when_no_targets_or_clean_diff(self) -> None:
        code_none, _, _ = run_cli(["--root", str(self.root)])
        self.assertEqual(code_none, 2)

        code_clean, _, _ = run_cli(["--root", str(self.root), "--diff", "HEAD"])
        self.assertEqual(code_clean, 2)

        code_missing, _, _ = run_cli(["--root", str(self.root), "does-not-exist.py"])
        self.assertEqual(code_missing, 2)

    def test_diff_enforces_core_namespace_on_modified_and_added_files(self) -> None:
        core_dir = self.root / "TruthMines" / "Core" / "Analysis"
        core_dir.mkdir(parents=True)
        mathlib_ext = core_dir / "MatrixExt.lean"
        mathlib_ext.write_text(
            "module\n"
            "namespace Matrix\n"
            "theorem ext_ok : True := trivial\n"
            "end Matrix\n",
            encoding="utf-8",
        )
        existing = core_dir / "Existing.lean"
        existing.write_text(
            "module\n"
            "namespace TruthMines.Core.Analysis.Existing\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Analysis.Existing\n",
            encoding="utf-8",
        )
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "Add Core files"], cwd=self.root, check=True, capture_output=True)

        # Explicit full-Core sweep passes when only valid subject and Mathlib extension files exist.
        code_sweep_ok, out_sweep_ok, err_sweep_ok = run_cli(["--root", str(self.root), "TruthMines/Core", "--json"])
        self.assertEqual(code_sweep_ok, 0, err_sweep_ok or out_sweep_ok)

        # Modifying an existing intentional Mathlib dot-notation extension file passes.
        mathlib_ext.write_text(
            "module\n"
            "namespace Matrix\n"
            "theorem ext_ok : True := trivial\n"
            "theorem ext_ok2 : True := trivial\n"
            "end Matrix\n",
            encoding="utf-8",
        )
        code_mod, out_mod, err_mod = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code_mod, 0, err_mod or out_mod)

        # Modifying an existing Core file to regress into flat Core, pre-Core, or wrong-subject
        # `TruthMines.*` namespaces fails both `--diff` and explicit directory sweeps.
        for bad_ns in (
            "TruthMines.Core.FlatOld",
            "TruthMines.LegacyOld",
            "TruthMines.Core.Algebra.Wrong",
        ):
            existing.write_text(
                "module\n"
                f"namespace {bad_ns}\n"
                "theorem ok : True := trivial\n"
                f"end {bad_ns}\n",
                encoding="utf-8",
            )
            code_bad_mod, out_bad_mod, err_bad_mod = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
            self.assertEqual(code_bad_mod, 1, err_bad_mod)
            payload_bad_mod = json.loads(out_bad_mod)
            self.assertEqual(
                [(f["check"], f["path"], f["line"]) for f in payload_bad_mod["findings"]],
                [("lean_static", "TruthMines/Core/Analysis/Existing.lean", 2)],
            )
            code_bad_sweep, out_bad_sweep, err_bad_sweep = run_cli(
                ["--root", str(self.root), "TruthMines/Core", "--json"]
            )
            self.assertEqual(code_bad_sweep, 1, err_bad_sweep)
            payload_bad_sweep = json.loads(out_bad_sweep)
            self.assertEqual(
                [(f["check"], f["path"], f["line"]) for f in payload_bad_sweep["findings"]],
                [("lean_static", "TruthMines/Core/Analysis/Existing.lean", 2)],
            )

        # Restore `Existing.lean` to valid subject namespace before testing newly added files.
        existing.write_text(
            "module\n"
            "namespace TruthMines.Core.Analysis.Existing\n"
            "theorem ok : True := trivial\n"
            "end TruthMines.Core.Analysis.Existing\n",
            encoding="utf-8",
        )

        # Adding a new Core file with a bare non-TruthMines namespace still fails (untracked and committed).
        added_bad = core_dir / "AddedBad.lean"
        added_bad.write_text(
            "module\n"
            "namespace WrongNs\n"
            "theorem bad : True := trivial\n"
            "end WrongNs\n",
            encoding="utf-8",
        )
        code_untracked, out_untracked, err_untracked = run_cli(
            ["--root", str(self.root), "--diff", "HEAD", "--json"]
        )
        self.assertEqual(code_untracked, 1, err_untracked)
        payload = json.loads(out_untracked)
        self.assertEqual(
            [(f["check"], f["path"], f["line"]) for f in payload["findings"]],
            [("lean_static", "TruthMines/Core/Analysis/AddedBad.lean", 2)],
        )

        # Staging and committing the newly added bad file against HEAD~1 also fails.
        subprocess.run(["git", "add", "TruthMines/Core/Analysis/AddedBad.lean"], cwd=self.root, check=True)
        subprocess.run(
            ["git", "commit", "-m", "Add bad Core file"],
            cwd=self.root,
            check=True,
            capture_output=True,
        )
        code_committed, out_committed, err_committed = run_cli(
            ["--root", str(self.root), "--diff", "HEAD~1", "--json"]
        )
        self.assertEqual(code_committed, 1, err_committed)
        payload_committed = json.loads(out_committed)
        self.assertEqual(
            [(f["check"], f["path"], f["line"]) for f in payload_committed["findings"]],
            [("lean_static", "TruthMines/Core/Analysis/AddedBad.lean", 2)],
        )

    def _write_file(self, rel_path: str, content: str) -> Path:
        path = self.root / rel_path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def _git_commit(self, msg: str) -> None:
        subprocess.run(["git", "add", "-A"], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", msg], cwd=self.root, check=True, capture_output=True)

    def test_results_package_clean_and_structural_errors(self) -> None:
        # Base repo with a Core module, another Results package, and a legacy top-level package.
        self._write_file(
            "TruthMines/Core/Algebra/Base.lean",
            "module\nnamespace TruthMines.Core.Algebra\npublic def baseVal : Nat := 1\nend TruthMines.Core.Algebra\n",
        )
        self._write_file(
            "TruthMines/Results/Other/Statement.lean",
            "module\n@[expose] public section\nnamespace TruthMines.Results.Other\n"
            "def Claim.c : Prop := True\nend TruthMines.Results.Other\n",
        )
        self._write_file(
            "TruthMines/Results/Other/Solution.lean",
            "module\npublic import TruthMines.Results.Other.Statement\nnamespace TruthMines.Results.Other\n"
            "public theorem c : Claim.c := trivial\nend TruthMines.Results.Other\n",
        )
        self._write_file(
            "TruthMines/OldPkg/Basic.lean",
            "theorem old_thm : True := trivial\n",
        )
        self._write_file(
            "TruthMines/OldPkg/Modern.lean",
            "module\npublic theorem mod_thm : True := trivial\n",
        )
        self._git_commit("Add base Core, Results/Other, and OldPkg")

        # 1. Clean new TruthMines/Results/Demo/ package passes with 0 errors and 0 warnings.
        self._write_file(
            "TruthMines/Results/Demo/Statement/Vocab.lean",
            "module\npublic import TruthMines.Core.Algebra.Base\npublic import TruthMines.Results.Other.Statement\n"
            "@[expose] public section\nnamespace TruthMines.Results.Demo\ndef v : Nat := 0\nend TruthMines.Results.Demo\n",
        )
        self._write_file(
            "TruthMines/Results/Demo/Statement.lean",
            "module\npublic import TruthMines.Results.Demo.Statement.Vocab\n"
            "@[expose] public section\nnamespace TruthMines.Results.Demo\n"
            "def Claim.main : Prop := True\nend TruthMines.Results.Demo\n",
        )
        self._write_file(
            "TruthMines/Results/Demo/Proof.lean",
            "module\npublic import TruthMines.Results.Demo.Statement\n"
            "namespace TruthMines.Results.Demo\npublic theorem helper : True := trivial\nend TruthMines.Results.Demo\n",
        )
        self._write_file(
            "TruthMines/Results/Demo/Solution.lean",
            "module\npublic import TruthMines.Results.Demo.Statement\nimport TruthMines.Results.Demo.Proof\n"
            "namespace TruthMines.Results.Demo\npublic theorem main : Claim.main := helper\nend TruthMines.Results.Demo\n",
        )
        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 0, err or out)
        payload = json.loads(out)
        self.assertEqual(payload["error_count"], 0)
        self.assertEqual(payload["warning_count"], 0)

        # 2. Root-level TruthMines/Results/Bad.lean is disallowed.
        bad_root = self._write_file("TruthMines/Results/Bad.lean", "module\n")
        code, out, _ = run_cli(["--root", str(self.root), str(bad_root), "--json"])
        self.assertEqual(code, 1)
        self.assertTrue(any("Root-level Lean module under `TruthMines/Results/`" in f["message"] for f in json.loads(out)["findings"]))
        bad_root.unlink()

        # 3. Over-deep Statement/Sub/Deep.lean and orphan Statement/Unused.lean fail.
        deep = self._write_file("TruthMines/Results/Demo/Statement/Sub/Deep.lean", "module\n")
        orphan = self._write_file("TruthMines/Results/Demo/Statement/Unused.lean", "module\n")
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        msgs = [f["message"] for f in json.loads(out)["findings"]]
        self.assertTrue(any("at most one level deep" in m for m in msgs))
        self.assertTrue(any("Orphan statement submodule" in m for m in msgs))
        deep.unlink()
        orphan.unlink()

        # 4. Statement missing module, having opaque, or importing Proof / Legacy fails.
        self._write_file(
            "TruthMines/Results/Demo/Statement.lean",
            "import TruthMines.Results.Demo.Proof\nimport TruthMines.OldPkg.Basic\n"
            "opaque secret : Nat := 0\ndef Claim.main : Prop := True\n",
        )
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        msgs = [f["message"] for f in json.loads(out)["findings"]]
        self.assertTrue(any("must start with a `module` header" in m for m in msgs))
        self.assertTrue(any("Disallowed `opaque`" in m for m in msgs))
        self.assertTrue(any("TruthMines.Results.Demo.Proof" in m for m in msgs))
        self.assertTrue(any("TruthMines.OldPkg.Basic" in m for m in msgs))

        # 5. Transitive disallowed import from Statement.lean via another package's Statement fails.
        self._write_file(
            "TruthMines/Results/Demo/Statement.lean",
            "module\npublic import TruthMines.Results.Demo.Statement.Vocab\n"
            "@[expose] public section\nnamespace TruthMines.Results.Demo\ndef Claim.main : Prop := True\nend TruthMines.Results.Demo\n",
        )
        self._write_file(
            "TruthMines/Results/Other/Statement.lean",
            "module\npublic import TruthMines.OldPkg.Basic\n@[expose] public section\n"
            "namespace TruthMines.Results.Other\ndef Claim.c : Prop := True\nend TruthMines.Results.Other\n",
        )
        code, out, _ = run_cli(
            ["--root", str(self.root), "TruthMines/Results/Demo/Statement.lean", "--json"]
        )
        self.assertEqual(code, 1)
        msgs = [f["message"] for f in json.loads(out)["findings"]]
        self.assertTrue(any("Disallowed transitive local import `TruthMines.OldPkg.Basic`" in m for m in msgs))
        # Restore Results/Other/Statement.lean.
        self._write_file(
            "TruthMines/Results/Other/Statement.lean",
            "module\n@[expose] public section\nnamespace TruthMines.Results.Other\n"
            "def Claim.c : Prop := True\nend TruthMines.Results.Other\n",
        )

        # 6. Solution.lean not directly importing Statement.lean fails.
        self._write_file(
            "TruthMines/Results/Demo/Solution.lean",
            "module\nimport TruthMines.Results.Demo.Proof\nnamespace TruthMines.Results.Demo\n"
            "public theorem main : Claim.main := helper\nend TruthMines.Results.Demo\n",
        )
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        self.assertTrue(
            any("must directly import `TruthMines.Results.Demo.Statement`" in f["message"] for f in json.loads(out)["findings"])
        )

        # Restore Demo/Solution.lean, commit, and verify deleting Statement.lean fails while deleting whole pkg passes.
        self._write_file(
            "TruthMines/Results/Demo/Solution.lean",
            "module\npublic import TruthMines.Results.Demo.Statement\nimport TruthMines.Results.Demo.Proof\n"
            "namespace TruthMines.Results.Demo\npublic theorem main : Claim.main := helper\nend TruthMines.Results.Demo\n",
        )
        self._git_commit("Commit Demo")
        (self.root / "TruthMines" / "Results" / "Demo" / "Statement.lean").unlink()
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        self.assertTrue(any("must define `Statement.lean`" in f["message"] for f in json.loads(out)["findings"]))

        # Deleting the entire Results/Demo package passes cleanly.
        for p in sorted((self.root / "TruthMines" / "Results" / "Demo").rglob("*.lean")):
            p.unlink()
        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 0, err or out)

    def test_top_level_package_block_and_unconditional_module_requirement(self) -> None:
        self._write_file(
            "TruthMines/Results/R1/Statement.lean",
            "module\n@[expose] public section\nnamespace TruthMines.Results.R1\ndef Claim.c : Prop := True\nend TruthMines.Results.R1\n",
        )
        self._write_file(
            "TruthMines/Results/R1/Solution.lean",
            "module\npublic import TruthMines.Results.R1.Statement\nnamespace TruthMines.Results.R1\n"
            "public theorem c : Claim.c := trivial\nend TruthMines.Results.R1\n",
        )
        self._git_commit("Base Results package")

        # 1. Any top-level Lean file or package outside Core/ and Results/ is unconditionally rejected.
        brand_new = self._write_file("TruthMines/BrandNew/Main.lean", "module\npublic theorem bn : True := trivial\n")
        brand_new_file = self._write_file("TruthMines/BrandNewSingle.lean", "module\npublic theorem bns : True := trivial\n")
        for cli_args in (
            ["--root", str(self.root), "--diff", "HEAD", "--json"],
            ["--root", str(self.root), "TruthMines/BrandNew/Main.lean", "TruthMines/BrandNewSingle.lean", "--json"],
        ):
            code, out, _ = run_cli(cli_args)
            self.assertEqual(code, 1)
            paths_blocked = {
                f["path"]
                for f in json.loads(out)["findings"]
                if "outside `TruthMines/Core/` and `TruthMines/Results/` is disallowed" in f["message"]
            }
            self.assertEqual(
                paths_blocked,
                {"TruthMines/BrandNew/Main.lean", "TruthMines/BrandNewSingle.lean"},
            )
        brand_new.unlink()
        brand_new_file.unlink()

        # 2. Every Lean file under TruthMines/Results/<Pkg>/ must start with `module` (unconditional error, 0 warnings).
        self._write_file(
            "TruthMines/Results/NoMod/Statement.lean",
            "@[expose] public section\nnamespace TruthMines.Results.NoMod\ndef Claim.c : Prop := True\nend TruthMines.Results.NoMod\n",
        )
        self._write_file(
            "TruthMines/Results/NoMod/Proof.lean",
            "import TruthMines.Results.NoMod.Statement\nnamespace TruthMines.Results.NoMod\ntheorem h : True := trivial\nend TruthMines.Results.NoMod\n",
        )
        self._write_file(
            "TruthMines/Results/NoMod/Solution.lean",
            "import TruthMines.Results.NoMod.Statement\nimport TruthMines.Results.NoMod.Proof\n"
            "namespace TruthMines.Results.NoMod\ntheorem c : Claim.c := h\nend TruthMines.Results.NoMod\n",
        )
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        payload = json.loads(out)
        self.assertEqual(payload["warning_count"], 0)
        err_paths = {
            f["path"]
            for f in payload["findings"]
            if f["severity"] == "error" and "must start with a `module` header" in f["message"]
        }
        self.assertEqual(
            err_paths,
            {
                "TruthMines/Results/NoMod/Statement.lean",
                "TruthMines/Results/NoMod/Proof.lean",
                "TruthMines/Results/NoMod/Solution.lean",
            },
        )

    def test_diff_deletion_only_and_empty_diff_handling(self) -> None:
        doc = self._write_file("docs/obsolete.md", "# Obsolete\n")
        stmt = self._write_file(
            "TruthMines/Results/R1/Statement.lean",
            "module\n@[expose] public section\nnamespace TruthMines.Results.R1\ndef Claim.c : Prop := True\nend TruthMines.Results.R1\n",
        )
        sol = self._write_file(
            "TruthMines/Results/R1/Solution.lean",
            "module\npublic import TruthMines.Results.R1.Statement\nnamespace TruthMines.Results.R1\n"
            "public theorem c : Claim.c := trivial\nend TruthMines.Results.R1\n",
        )
        self._git_commit("Initial files for deletion tests")

        # 1. Truly empty diff -> exit code 2.
        code, _, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 2)
        self.assertIn("no targets resolved", err)

        # 2. Deleting only a tracked non-Lean file -> passes cleanly (exit code 0).
        doc.unlink()
        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 0, err or out)
        payload = json.loads(out)
        self.assertTrue(payload["passed"])
        self.assertEqual(payload["error_count"], 0)
        self._write_file("docs/obsolete.md", "# Obsolete\n")

        # 3. Deleting only Results/R1/Statement.lean while Solution.lean remains -> exit code 1.
        stmt.unlink()
        code, out, _ = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 1)
        payload = json.loads(out)
        self.assertTrue(
            any("Statement.lean" in f["message"] for f in payload["findings"] if f["severity"] == "error"),
            payload,
        )

        # 4. Deleting both Statement.lean and Solution.lean (entire package removed) -> exit code 0.
        sol.unlink()
        code, out, err = run_cli(["--root", str(self.root), "--diff", "HEAD", "--json"])
        self.assertEqual(code, 0, err or out)
        payload = json.loads(out)
        self.assertTrue(payload["passed"])
        self.assertEqual(payload["error_count"], 0)


if __name__ == "__main__":
    unittest.main()
