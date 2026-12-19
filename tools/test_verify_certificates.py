"""Behavior tests for `tools/verify_certificates.py`."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

if __package__:
    from . import verify_certificates as vc
else:
    import verify_certificates as vc


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class VerifyCertificatesTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "TruthMines" / "Sample").mkdir(parents=True)
        (self.root / "TruthMines" / "Sample" / "Main.lean").write_text("theorem sample : True := trivial\n")

    def _create_family(
        self,
        name: str = "sample-cert",
        *,
        tier: str = "standard",
        verifier_body: str | None = None,
        extra_manifest: str = "",
        include_negative: bool = True,
        include_positive: bool = True,
    ) -> tuple[Path, bytes]:
        fam = self.root / "certificates" / name
        (fam / "check").mkdir(parents=True, exist_ok=True)
        (fam / "data").mkdir(parents=True, exist_ok=True)
        cert_bytes = b'{"sum": 42}\n'
        (fam / "data" / "cert.json").write_bytes(cert_bytes)
        bad_bytes = b'{"sum": 41}\n'
        (fam / "data" / "bad.json").write_bytes(bad_bytes)

        script = verifier_body or (
            "import json, sys\n"
            "data = json.loads(open(sys.argv[1]).read())\n"
            "if data.get('sum') != 42:\n"
            "    print('sum mismatch', file=sys.stderr)\n"
            "    sys.exit(2)\n"
            "print('verified sum=42')\n"
        )
        (fam / "check" / "verify.py").write_text(script, encoding="utf-8")

        checks_toml = []
        if include_positive:
            checks_toml.append(
                '[[claims.checks]]\n'
                'name = "verify-main"\n'
                'kind = "positive"\n'
                'argv = ["{python}", "-E", "-B", "check/verify.py", "data/cert.json"]\n'
                'timeout_seconds = 30\n'
                'expect_stdout_contains = ["verified sum=42"]\n'
            )
        if include_negative:
            checks_toml.append(
                '[[claims.checks]]\n'
                'name = "reject-tampered"\n'
                'kind = "negative"\n'
                'argv = ["{python}", "-E", "-B", "check/verify.py", "data/bad.json"]\n'
                'timeout_seconds = 30\n'
                'expect_exit = 2\n'
                'expect_stderr_contains = ["sum mismatch"]\n'
            )

        manifest = (
            'schema_version = 1\n'
            f'family = "{name}"\n'
            'description = "Sample family"\n\n'
            '[[claims]]\n'
            'id = "main-bound"\n'
            'summary = "Verifies sum=42 certificate"\n'
            f'tier = "{tier}"\n'
            'lean_reduction = ["TruthMines.Sample.Main"]\n'
            f'{extra_manifest}\n'
            '[[claims.inputs]]\n'
            'path = "data/cert.json"\n'
            f'sha256 = "{_sha256(cert_bytes)}"\n\n'
            + "\n".join(checks_toml)
        )
        (fam / "manifest.toml").write_text(manifest, encoding="utf-8")
        return fam, cert_bytes

    def test_valid_manifest_runs_positive_and_negative_checks(self) -> None:
        self._create_family()
        (self.root / "certificates" / "README.md").write_text("# Certificates\n")
        report = vc.audit_certificates(self.root, scan_all=True, tier="standard")
        self.assertTrue(report.passed, report)
        self.assertEqual(report.families, ["sample-cert"])
        self.assertEqual(len(report.claims), 1)
        self.assertEqual(report.claims[0].status, "passed")
        self.assertEqual([c.name for c in report.claims[0].check_results], ["verify-main", "reject-tampered"])

    def test_build_step_runs_in_isolated_build_dir_without_dirtying_family(self) -> None:
        fam, cert_bytes = self._create_family(
            extra_manifest=(
                '[[claims.build]]\n'
                'name = "build-runner"\n'
                'argv = ["{python}", "-E", "-B", "check/make_bin.py", "{build_dir}/runner.sh"]\n'
                'timeout_seconds = 30\n'
            )
        )
        (fam / "check" / "make_bin.py").write_text(
            "import os, stat, sys\n"
            "out = sys.argv[1]\n"
            "open(out, 'w').write('#!/bin/sh\\ngrep -q 42 \"$1\"\\n')\n"
            "os.chmod(out, os.stat(out).st_mode | stat.S_IXUSR)\n",
            encoding="utf-8",
        )
        manifest = (
            'schema_version = 1\n'
            'family = "sample-cert"\n'
            '[[claims]]\n'
            'id = "compiled-check"\n'
            'summary = "Uses isolated build output"\n'
            'tier = "standard"\n'
            '[[claims.inputs]]\n'
            'path = "data/cert.json"\n'
            f'sha256 = "{_sha256(cert_bytes)}"\n'
            '[[claims.build]]\n'
            'name = "build-runner"\n'
            'argv = ["{python}", "-E", "-B", "check/make_bin.py", "{build_dir}/runner.sh"]\n'
            'timeout_seconds = 30\n'
            '[[claims.checks]]\n'
            'name = "pos"\n'
            'kind = "positive"\n'
            'argv = ["{build_dir}/runner.sh", "data/cert.json"]\n'
            'timeout_seconds = 30\n'
            '[[claims.checks]]\n'
            'name = "neg"\n'
            'kind = "negative"\n'
            'argv = ["{build_dir}/runner.sh", "data/bad.json"]\n'
            'timeout_seconds = 30\n'
        )
        (fam / "manifest.toml").write_text(manifest, encoding="utf-8")
        before = sorted(p.relative_to(fam).as_posix() for p in fam.rglob("*"))
        report = vc.audit_certificates(self.root, scan_all=True, tier="standard")
        after = sorted(p.relative_to(fam).as_posix() for p in fam.rglob("*"))
        self.assertTrue(report.passed, report)
        self.assertEqual(before, after)

    def test_missing_manifest_and_stray_top_level_files_fail(self) -> None:
        (self.root / "certificates" / "unmanaged").mkdir(parents=True)
        (self.root / "certificates" / "stray.txt").write_text("oops")
        report = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report.passed)
        joined = "\n".join(report.errors)
        self.assertIn("missing required manifest.toml", joined)
        self.assertIn("stray top-level file", joined)

    def test_missing_negative_or_positive_check_fails(self) -> None:
        self._create_family(name="pos-only", include_negative=False)
        report = vc.audit_certificates(self.root, targets=["certificates/pos-only"])
        self.assertFalse(report.passed)
        self.assertIn("at least one `negative`", "\n".join(report.errors))

        self._create_family(name="neg-only", include_positive=False)
        report2 = vc.audit_certificates(self.root, targets=["certificates/neg-only"])
        self.assertFalse(report2.passed)
        self.assertIn("at least one `positive`", "\n".join(report2.errors))

    def test_negative_check_passing_zero_fails(self) -> None:
        self._create_family(verifier_body="print('verified sum=42')\n")
        report = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report.passed)
        self.assertEqual(report.claims[0].status, "failed")
        self.assertIn("exited with 0, expected 2", "\n".join(report.claims[0].errors))

    def test_sha256_mismatch_and_unknown_keys_and_path_traversal_fail(self) -> None:
        fam, _ = self._create_family()
        (fam / "data" / "cert.json").write_bytes(b'{"sum": 999}\n')
        report = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report.passed)
        self.assertIn("SHA-256 mismatch", "\n".join(report.claims[0].errors))

        (fam / "manifest.toml").write_text(
            (fam / "manifest.toml").read_text() + '\nunknown_field = true\n',
            encoding="utf-8",
        )
        report2 = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report2.passed)
        self.assertIn("unknown key(s): unknown_field", "\n".join(report2.errors))

        (fam / "manifest.toml").write_text(
            'schema_version = 1\nfamily = "sample-cert"\n[[claims]]\nid = "x"\nsummary = "x"\ntier = "standard"\n'
            '[[claims.inputs]]\npath = "../escape.json"\nsha256 = "' + "0" * 64 + '"\n'
            '[[claims.checks]]\nname = "p"\nkind = "positive"\nargv = ["true"]\ntimeout_seconds = 5\n'
            '[[claims.checks]]\nname = "n"\nkind = "negative"\nargv = ["false"]\ntimeout_seconds = 5\n',
            encoding="utf-8",
        )
        report3 = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report3.passed)
        self.assertIn("must stay within the family directory", "\n".join(report3.errors))

    def test_zenodo_doi_allowed_and_arbitrary_urls_rejected(self) -> None:
        fam, _ = self._create_family(
            extra_manifest=(
                '[[claims.inputs]]\n'
                'zenodo_doi = "10.5281/zenodo.1234567"\n'
                'filename = "data/huge.bin"\n'
                f'sha256 = "{"a" * 64}"\n'
            )
        )
        report = vc.audit_certificates(self.root, scan_all=True)
        self.assertTrue(report.passed, report)

        # Reject mutable GitHub release URLs masquerading as external inputs.
        bad_text = (fam / "manifest.toml").read_text().replace(
            'zenodo_doi = "10.5281/zenodo.1234567"',
            'zenodo_doi = "https://github.com/org/repo/releases/download/v1/huge.bin"',
        )
        (fam / "manifest.toml").write_text(bad_text, encoding="utf-8")
        report2 = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report2.passed)
        self.assertIn("invalid Zenodo DOI", "\n".join(report2.errors))

    def test_heavy_tier_never_silently_passes(self) -> None:
        self._create_family(name="heavy-cert", tier="heavy")
        report_std = vc.audit_certificates(self.root, scan_all=True, tier="standard")
        self.assertTrue(report_std.passed)
        self.assertEqual(report_std.deferred_heavy, ["heavy-cert/main-bound"])
        self.assertEqual(report_std.claims[0].status, "deferred_heavy")

        report_strict = vc.audit_certificates(
            self.root, scan_all=True, tier="standard", require_all_tiers=True
        )
        self.assertFalse(report_strict.passed)
        self.assertIn("deferred heavy claim(s)", "\n".join(report_strict.errors))

        report_all = vc.audit_certificates(self.root, scan_all=True, tier="all")
        self.assertTrue(report_all.passed, report_all)
        self.assertEqual(report_all.deferred_heavy, [])
        self.assertEqual(report_all.claims[0].status, "passed")

    def test_timeout_fails_check(self) -> None:
        fam, _ = self._create_family(
            verifier_body="import time; time.sleep(5)\n"
        )
        text = (fam / "manifest.toml").read_text().replace("timeout_seconds = 30", "timeout_seconds = 1")
        (fam / "manifest.toml").write_text(text, encoding="utf-8")
        report = vc.audit_certificates(self.root, scan_all=True)
        self.assertFalse(report.passed)
        self.assertTrue(report.claims[0].check_results[0].timed_out)

    def test_diff_mode_catches_deletion_only_changes(self) -> None:
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "Test"], cwd=self.root, check=True)
        fam, _ = self._create_family()
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "initial"], cwd=self.root, check=True)
        base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()

        # Delete a declared input file (deletion-only diff!) and verify `--diff` catches it.
        (fam / "data" / "cert.json").unlink()
        report = vc.audit_certificates(self.root, diff_base=base)
        self.assertFalse(report.passed)
        self.assertEqual(report.families, ["sample-cert"])
        self.assertIn("missing declared input", "\n".join(report.claims[0].errors))

    def test_cli_json_output(self) -> None:
        self._create_family()
        proc = subprocess.run(
            [sys.executable, "-E", "-B", str(Path(__file__).resolve().parent / "verify_certificates.py"),
             "--root", str(self.root), "--all", "--json"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["passed"])
        self.assertEqual(payload["families"], ["sample-cert"])

    def test_file_target_and_missing_lean_reduction_validation(self) -> None:
        fam, _ = self._create_family()
        report = vc.audit_certificates(self.root, targets=["certificates/sample-cert/data/cert.json"])
        self.assertTrue(report.passed, report)
        self.assertEqual(report.families, ["sample-cert"])

        bad = (fam / "manifest.toml").read_text().replace(
            'lean_reduction = ["TruthMines.Sample.Main"]',
            'lean_reduction = ["TruthMines.Sample.NonExistent"]',
        )
        (fam / "manifest.toml").write_text(bad, encoding="utf-8")
        report2 = vc.audit_certificates(self.root, targets=["certificates/sample-cert"])
        self.assertFalse(report2.passed)
        self.assertIn("does not match any tracked `TruthMines/**/*.lean` module", "\n".join(report2.errors))


class TestWorkflowHeavyCertificates(unittest.TestCase):
    def test_ci_gates_heavy_certificate_claims(self) -> None:
        ci = (Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        static_block = ci.split("\n  lean-verify:\n", 1)[0]
        heavy_block = ci.split("\n  heavy-certificates:\n", 1)[1].split("\n  ci-gate:\n", 1)[0]
        gate_block = ci.split("\n  ci-gate:\n", 1)[1].split("\n  warm-lean:\n", 1)[0]

        self.assertIn("run_heavy_certificates:", static_block)
        self.assertIn('"tools/verify_certificates.py"', static_block)
        self.assertIn('"standard"', static_block)
        self.assertIn('"--json"', static_block)
        self.assertIn("deferred_heavy", static_block)

        self.assertIn("needs: static-checks", heavy_block)
        self.assertIn("if: needs.static-checks.outputs.run_heavy_certificates == 'true'", heavy_block)
        self.assertIn("timeout-minutes: 360", heavy_block)
        self.assertIn("libgmp-dev", heavy_block)
        self.assertIn("tools/verifier-requirements.txt", heavy_block)
        self.assertIn('tools/verify_certificates.py --diff "$BASE_SHA" --tier heavy', heavy_block)

        self.assertIn("needs: [static-checks, lean-foundation, lean-verify, lean-join, heavy-certificates]", gate_block)
        self.assertIn('if [ "$RUN_HEAVY_CERTS" = "true" ]; then', gate_block)
        self.assertIn('if [ "$HEAVY_CERTS_RESULT" != "success" ]; then', gate_block)


if __name__ == "__main__":
    unittest.main()
