from __future__ import annotations

import contextlib
import hashlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_spec as mod  # noqa: E402


SAMPLE_LEAN_WITH_COMMENTS = """/-!
# Secret Problem Conjecture Title

This docstring reveals the intended conjecture name and should vanish in blind mode.
/- Nested block comment inside module docstring -/
Still inside module docstring.
-/
import Mathlib.Data.Nat.Basic

-- Leading single-line hint comment
/-- Docstring claiming every natural number is nonnegative -/
@[simp]
theorem sample_bound (n : Nat) (h : n >= 1) : n + 0 >= 1 := by
  -- proof comment
  omega

private noncomputable def helper_val' (x' : Nat) : Nat := x' + 1 -- inline trailing comment

abbrev SampleAlias := Nat

structure SampleRecord where
  field : Nat

inductive SampleKind
  | alpha
  | beta

class SampleClass (α : Type) where
  measure : α -> Nat

class inductive SampleClassInductive : Prop
  | mk : SampleClassInductive

lemma sample_lemma : True := trivial
"""

SAMPLE_SOURCE_STATEMENT = (
    "For every natural number n >= 1, n + 0 >= 1."
)


def make_checklist(
    *,
    overrides: dict[str, tuple[str, str]] | None = None,
) -> list[dict[str, str]]:
    overrides = overrides or {}
    items: list[dict[str, str]] = []
    for dim in mod.CHECKLIST_DIMENSIONS:
        status, note = overrides.get(dim, ("pass", f"{dim} aligns with source."))
        items.append({"name": dim, "status": status, "note": note})
    return items


def make_verdict_json(
    *,
    status: str = "PASS",
    summary: str = "Lean specification faithfully matches the source statement.",
    checklist: list[dict[str, str]] | None = None,
    issues: list[dict[str, str]] | None = None,
) -> str:
    payload = {
        "status": status,
        "summary": summary,
        "checklist": make_checklist() if checklist is None else checklist,
        "issues": [] if issues is None else issues,
    }
    return json.dumps(payload, indent=2)


def run_cli(
    argv: list[str],
    *,
    runner: mod.CommandRunner | None = None,
) -> tuple[int, str, str]:
    stdout = io.StringIO()
    stderr = io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        code = mod.main(argv, runner=runner)
    return code, stdout.getvalue(), stderr.getvalue()


class StripCommentsAndSpecExtractionTest(unittest.TestCase):
    def test_strips_line_block_nested_and_doc_comments_while_preserving_literals(self) -> None:
        source = (
            "/-!\n"
            "Module header\n"
            "\n"
            "/- nested /- deep -/ still nested -/\n"
            "after nested\n"
            "-/\n"
            "-- top line comment\n"
            "/-- docstring for msg -/\n"
            'def msg := "keep -- dash and /- block -/ and \\"quote\\" and \\\\" -- strip this\n'
            'def raw_msg := r#"raw -- dash /- nested -/ text"# -- strip raw trailing\n'
            'def not_raw := bar"regular -- kept" -- strip after regular\n'
            "def chars : List Char := ['-', '/', '\"', '\\'', '\\\\', '\\x2d'] -- strip char trailing\n"
            "def x' (y' : Nat) : Nat := y' + 1 -- identifier primes are not char literals\n"
            "def «weird -- name» := 42 -- comment after guillemet\n"
            "def inline_sep := 1/-inline-/+2\n"
            'def multiline_str := "line 1\n'
            "  \n"
            '-- not a comment inside string\n'
            '/- not a block comment -/" -- real comment\n'
        )

        stripped = mod.strip_lean_comments(source)

        self.assertNotIn("Module header", stripped)
        self.assertNotIn("still nested", stripped)
        self.assertNotIn("top line comment", stripped)
        self.assertNotIn("docstring for msg", stripped)
        self.assertNotIn("strip this", stripped)
        self.assertNotIn("strip raw trailing", stripped)
        self.assertNotIn("strip after regular", stripped)
        self.assertNotIn("strip char trailing", stripped)
        self.assertNotIn("identifier primes are not char literals", stripped)
        self.assertNotIn("comment after guillemet", stripped)
        self.assertNotIn("real comment", stripped)

        self.assertIn(
            'def msg := "keep -- dash and /- block -/ and \\"quote\\" and \\\\"',
            stripped,
        )
        self.assertIn('def raw_msg := r#"raw -- dash /- nested -/ text"#', stripped)
        self.assertIn('def not_raw := bar"regular -- kept"', stripped)
        self.assertIn("def chars : List Char := ['-', '/', '\"', '\\'', '\\\\', '\\x2d']", stripped)
        self.assertIn("def x' (y' : Nat) : Nat := y' + 1", stripped)
        self.assertIn("def «weird -- name» := 42", stripped)
        self.assertIn("def inline_sep := 1 +2", stripped)
        self.assertIn(
            'def multiline_str := "line 1\n  \n-- not a comment inside string\n/- not a block comment -/"',
            stripped,
        )

    def test_extract_blind_spec_hashes_comment_invariance_and_declarations(self) -> None:
        spec_a = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label="TruthMines/Sample/Main.lean",
            strip_comments=True,
        )
        modified_comments = SAMPLE_LEAN_WITH_COMMENTS.replace(
            "Leading single-line hint comment",
            "Completely rewritten commentary",
        )
        spec_b = mod.extract_blind_spec(
            modified_comments,
            path_label="TruthMines/Sample/Main.lean",
            strip_comments=True,
        )
        spec_keep = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label="TruthMines/Sample/Main.lean",
            strip_comments=False,
        )

        self.assertEqual(
            spec_a.raw_sha256,
            hashlib.sha256(SAMPLE_LEAN_WITH_COMMENTS.encode("utf-8")).hexdigest(),
        )
        self.assertNotEqual(spec_a.raw_sha256, spec_b.raw_sha256)
        self.assertEqual(spec_a.blind_sha256, spec_b.blind_sha256)
        self.assertTrue(spec_a.stripped_comments)
        self.assertFalse(spec_keep.stripped_comments)
        self.assertEqual(spec_keep.raw_sha256, spec_keep.blind_sha256)
        self.assertIn("Secret Problem Conjecture Title", spec_keep.lean_code)
        self.assertNotIn("Secret Problem Conjecture Title", spec_a.lean_code)

        self.assertEqual(
            spec_a.declarations,
            (
                "sample_bound",
                "helper_val'",
                "SampleAlias",
                "SampleRecord",
                "SampleKind",
                "SampleClass",
                "SampleClassInductive",
                "sample_lemma",
            ),
        )

    def test_extract_declarations_ignores_comments_and_strings(self) -> None:
        source = (
            "-- theorem commented_out : True := trivial\n"
            "/- def blocked_out := 1 -/\n"
            'def real_str := "\nlemma fake_inside_string : True := trivial\n"\n'
            "theorem real_thm : True := trivial\n"
        )
        spec = mod.extract_blind_spec(source, path_label="Demo.lean", strip_comments=False)
        self.assertEqual(spec.declarations, ("real_str", "real_thm"))


class PromptIsolationAndVendorAdapterTest(unittest.TestCase):
    def test_pass1_prompt_is_strictly_blind(self) -> None:
        spec = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label="TruthMines/SecretConjectureName/Disproof.lean",
            strip_comments=True,
        )
        pass1 = mod.build_backtranslation_prompt(spec)

        self.assertIn("theorem sample_bound", pass1)
        self.assertNotIn("Secret Problem Conjecture Title", pass1)
        self.assertNotIn("SecretConjectureName", pass1)
        self.assertNotIn("Disproof.lean", pass1)
        self.assertNotIn(SAMPLE_SOURCE_STATEMENT, pass1)

    def test_pass2_prompt_contains_code_backtranslation_source_and_dimensions(self) -> None:
        spec = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label="TruthMines/Sample/Main.lean",
            strip_comments=True,
        )
        back_translation = "For every natural number n with n >= 1, n + 0 >= 1."
        pass2 = mod.build_referee_prompt(spec, back_translation, SAMPLE_SOURCE_STATEMENT)

        self.assertIn(spec.lean_code.strip(), pass2)
        self.assertIn(back_translation, pass2)
        self.assertIn(SAMPLE_SOURCE_STATEMENT, pass2)
        for dim in mod.CHECKLIST_DIMENSIONS:
            self.assertIn(dim, pass2)

    def test_vendor_adapters_table_matches_cli_contracts_without_model_flags(self) -> None:
        self.assertEqual(set(mod.VENDOR_ADAPTERS.keys()), {"claude", "codex", "gemini"})
        cwd = Path("isolated_empty_dir")
        prompt = "Translate {x : Nat} : x = x -> {status: \"PASS\"}"

        claude_cmd, claude_stdin = mod.VENDOR_ADAPTERS["claude"].build_command(
            cwd=cwd, prompt=prompt
        )
        self.assertEqual(
            claude_cmd,
            ["claude", "-p", "--permission-mode", "dontAsk", "--allowedTools", ""],
        )
        self.assertEqual(claude_stdin, prompt)

        codex_cmd, codex_stdin = mod.VENDOR_ADAPTERS["codex"].build_command(
            cwd=cwd, prompt=prompt
        )
        self.assertEqual(
            codex_cmd,
            [
                "codex",
                "exec",
                "-s",
                "read-only",
                "--skip-git-repo-check",
                "--ephemeral",
                "-C",
                str(cwd),
                "-",
            ],
        )
        self.assertEqual(codex_stdin, prompt)

        gemini_cmd, gemini_stdin = mod.VENDOR_ADAPTERS["gemini"].build_command(
            cwd=cwd, prompt=prompt
        )
        self.assertEqual(
            gemini_cmd,
            ["agy", "--mode", "plan", "-p", prompt],
        )
        self.assertIsNone(gemini_stdin)
        self.assertLess(gemini_cmd.index("--mode"), gemini_cmd.index("-p"))

        for cmd in (claude_cmd, codex_cmd, gemini_cmd):
            self.assertNotIn("--model", cmd)
            self.assertNotIn("-m", cmd)


class VerdictParsingAndConsistencyTest(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label="TruthMines/Sample/Main.lean",
            strip_comments=True,
        )

    def test_parses_fenced_json_and_canonicalizes_checklist_order(self) -> None:
        reversed_checklist = list(reversed(make_checklist()))
        raw_output = (
            "Here is the structured audit verdict:\n\n"
            "```json\n"
            f"{make_verdict_json(status='PASS', checklist=reversed_checklist)}\n"
            "```\n"
        )
        verdict = mod.parse_and_validate_verdict(
            raw_output,
            translator="claude",
            referee="codex",
            spec=self.spec,
            back_translation="Plain-math back-translation.",
        )

        self.assertEqual(verdict.status, "PASS")
        self.assertEqual(verdict.translator, "claude")
        self.assertEqual(verdict.referee, "codex")
        self.assertEqual(verdict.raw_sha256, self.spec.raw_sha256)
        self.assertEqual(verdict.blind_sha256, self.spec.blind_sha256)
        self.assertEqual(
            tuple(item.name for item in verdict.checklist),
            mod.CHECKLIST_DIMENSIONS,
        )
        serialized = mod.verdict_to_dict(verdict)
        self.assertTrue(serialized["cross_vendor"])

        md = mod.format_verdict_markdown(verdict, source_statement=SAMPLE_SOURCE_STATEMENT)
        self.assertIn("- Status: `PASS`", md)
        self.assertIn(self.spec.raw_sha256, md)
        self.assertIn(SAMPLE_SOURCE_STATEMENT, md)
        self.assertIn("Plain-math back-translation.", md)

    def test_rejects_pass_when_checklist_item_fails(self) -> None:
        raw = make_verdict_json(
            status="PASS",
            checklist=make_checklist(
                overrides={"inequality_direction": ("fail", "Lean uses <= instead of <.")}
            ),
        )
        with self.assertRaisesRegex(ValueError, "Inconsistent PASS"):
            mod.parse_and_validate_verdict(
                raw, translator="claude", referee="codex", spec=self.spec
            )

    def test_rejects_pass_when_blocker_issue_present(self) -> None:
        raw = make_verdict_json(
            status="PASS",
            issues=[
                {
                    "category": "non_vacuity",
                    "severity": "blocker",
                    "message": "Hypothesis implies False.",
                }
            ],
        )
        with self.assertRaisesRegex(ValueError, "Inconsistent PASS"):
            mod.parse_and_validate_verdict(
                raw, translator="claude", referee="codex", spec=self.spec
            )

    def test_rejects_pass_when_checklist_item_unclear(self) -> None:
        raw = make_verdict_json(
            status="PASS",
            checklist=make_checklist(
                overrides={"domains": ("unclear", "Unclear if coercion matches reals.")}
            ),
        )
        with self.assertRaisesRegex(ValueError, "Inconsistent PASS"):
            mod.parse_and_validate_verdict(
                raw, translator="claude", referee="codex", spec=self.spec
            )

    def test_rejects_missing_required_checklist_dimension(self) -> None:
        incomplete = [item for item in make_checklist() if item["name"] != "non_vacuity"]
        raw = make_verdict_json(status="PASS", checklist=incomplete)
        with self.assertRaisesRegex(ValueError, "non_vacuity"):
            mod.parse_and_validate_verdict(
                raw, translator="claude", referee="codex", spec=self.spec
            )

    def test_allows_fail_with_blocker_and_needs_review_with_unclear(self) -> None:
        fail_raw = make_verdict_json(
            status="FAIL",
            checklist=make_checklist(
                overrides={"boundary_cases": ("fail", "Fails at n = 0.")}
            ),
            issues=[
                {
                    "category": "boundary_cases",
                    "severity": "blocker",
                    "message": "Zero case excluded silently.",
                }
            ],
        )
        fail_verdict = mod.parse_and_validate_verdict(
            fail_raw, translator="claude", referee="codex", spec=self.spec
        )
        self.assertEqual(fail_verdict.status, "FAIL")
        self.assertEqual(len(fail_verdict.issues), 1)

        review_raw = make_verdict_json(
            status="NEEDS_REVIEW",
            checklist=make_checklist(
                overrides={"faithfulness": ("unclear", "Definition equivalence needs check.")}
            ),
        )
        review_verdict = mod.parse_and_validate_verdict(
            review_raw, translator="claude", referee="codex", spec=self.spec
        )
        self.assertEqual(review_verdict.status, "NEEDS_REVIEW")


class CliPacketVerifyAndRunTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.lean_file = self.tmp / "TargetSpec.lean"
        self.lean_file.write_text(SAMPLE_LEAN_WITH_COMMENTS, encoding="utf-8")
        self.source_file = self.tmp / "source.txt"
        self.source_file.write_text(SAMPLE_SOURCE_STATEMENT + "\n", encoding="utf-8")

    def test_packet_command_is_deterministic_and_keeps_pass1_blind(self) -> None:
        code1, out1, err1 = run_cli(
            [
                "packet",
                str(self.lean_file),
                "--source",
                SAMPLE_SOURCE_STATEMENT,
                "--format",
                "json",
            ]
        )
        code2, out2, err2 = run_cli(
            [
                "packet",
                str(self.lean_file),
                "--source",
                SAMPLE_SOURCE_STATEMENT,
                "--format",
                "json",
            ]
        )
        self.assertEqual(code1, 0, err1)
        self.assertEqual(code2, 0, err2)
        self.assertEqual(out1, out2)

        packet = json.loads(out1)
        expected_raw = hashlib.sha256(SAMPLE_LEAN_WITH_COMMENTS.encode("utf-8")).hexdigest()
        self.assertEqual(packet["raw_sha256"], expected_raw)
        self.assertNotEqual(packet["blind_sha256"], expected_raw)
        self.assertTrue(packet["stripped_comments"])
        self.assertEqual(packet["source_statement"], SAMPLE_SOURCE_STATEMENT)
        self.assertNotIn(SAMPLE_SOURCE_STATEMENT, packet["pass1_prompt"])
        self.assertNotIn("Secret Problem Conjecture Title", packet["pass1_prompt"])

        code_md, out_md, err_md = run_cli(
            ["packet", str(self.lean_file), "--source-file", str(self.source_file), "--format", "markdown"]
        )
        self.assertEqual(code_md, 0, err_md)
        self.assertIn("# Blind Specification Audit Packet", out_md)
        self.assertIn(expected_raw, out_md)

    def test_verify_accepts_valid_verdicts_and_rejects_drift_or_inconsistent_pass(self) -> None:
        spec = mod.extract_blind_spec(
            SAMPLE_LEAN_WITH_COMMENTS,
            path_label=self.lean_file.as_posix(),
            strip_comments=True,
        )
        pass_verdict = mod.parse_and_validate_verdict(
            make_verdict_json(status="PASS"),
            translator="claude",
            referee="codex",
            spec=spec,
            back_translation="For all natural numbers n >= 1, n + 0 >= 1.",
        )
        verdict_path = self.tmp / "verdict_pass.json"
        verdict_path.write_text(json.dumps(mod.verdict_to_dict(pass_verdict), indent=2), encoding="utf-8")

        code, out, err = run_cli(
            ["verify", str(verdict_path), "--lean", str(self.lean_file), "--format", "json"]
        )
        self.assertEqual(code, 0, err)
        self.assertEqual(json.loads(out)["status"], "PASS")

        # Valid FAIL verdict exits 1.
        fail_verdict = mod.parse_and_validate_verdict(
            make_verdict_json(
                status="FAIL",
                checklist=make_checklist(overrides={"domains": ("fail", "Wrong domain.")}),
            ),
            translator="claude",
            referee="codex",
            spec=spec,
            back_translation="Uses Int instead of Nat.",
        )
        fail_path = self.tmp / "verdict_fail.json"
        fail_path.write_text(json.dumps(mod.verdict_to_dict(fail_verdict), indent=2), encoding="utf-8")
        code_fail, _, err_fail = run_cli(["verify", str(fail_path), "--lean", str(self.lean_file)])
        self.assertEqual(code_fail, 1, err_fail)

        # Inconsistent saved PASS with failed checklist item exits 2.
        bad_pass_checklist = mod.verdict_to_dict(pass_verdict)
        bad_pass_checklist["checklist"] = make_checklist(
            overrides={"quantifiers": ("fail", "Quantifier order inverted.")}
        )
        bad_cl_path = self.tmp / "verdict_bad_checklist.json"
        bad_cl_path.write_text(json.dumps(bad_pass_checklist), encoding="utf-8")
        code_bad_cl, _, err_bad_cl = run_cli(
            ["verify", str(bad_cl_path), "--lean", str(self.lean_file)]
        )
        self.assertEqual(code_bad_cl, 2)
        self.assertIn("Inconsistent PASS", err_bad_cl)

        # Inconsistent saved PASS with blocker issue exits 2.
        bad_pass_blocker = mod.verdict_to_dict(pass_verdict)
        bad_pass_blocker["issues"] = [
            {
                "category": "faithfulness",
                "severity": "blocker",
                "message": "Conclusion is strictly weaker than source.",
            }
        ]
        bad_bl_path = self.tmp / "verdict_bad_blocker.json"
        bad_bl_path.write_text(json.dumps(bad_pass_blocker), encoding="utf-8")
        code_bad_bl, _, err_bad_bl = run_cli(
            ["verify", str(bad_bl_path), "--lean", str(self.lean_file)]
        )
        self.assertEqual(code_bad_bl, 2)
        self.assertIn("Inconsistent PASS", err_bad_bl)

        # Drifted Lean file changes SHA-256 -> verify MUST reject with exit 2.
        self.lean_file.write_text(
            SAMPLE_LEAN_WITH_COMMENTS + "\n-- harmless drift\n",
            encoding="utf-8",
        )
        code_drift, _, err_drift = run_cli(
            ["verify", str(verdict_path), "--lean", str(self.lean_file)]
        )
        self.assertEqual(code_drift, 2)
        self.assertIn("SHA-256 drift", err_drift)

    def test_run_enforces_empty_dir_isolation_writes_artifacts_and_exit_codes(self) -> None:
        recorded_calls: list[dict[str, object]] = []

        def make_fake_runner(referee_stdout: str, *, fail_pass1: bool = False) -> mod.CommandRunner:
            call_count = 0

            def fake_runner(
                cmd: list[str] | tuple[str, ...],
                cwd: Path,
                stdin_text: str | None,
                timeout: int,
            ) -> mod.CommandOutput:
                nonlocal call_count
                call_count += 1
                entries = list(cwd.iterdir())
                recorded_calls.append(
                    {
                        "pass": call_count,
                        "cmd": list(cmd),
                        "cwd": cwd,
                        "cwd_exists": cwd.is_dir(),
                        "cwd_entries": entries,
                        "stdin_text": stdin_text,
                        "timeout": timeout,
                    }
                )
                if call_count == 1:
                    if fail_pass1:
                        return mod.CommandOutput(returncode=1, stdout="", stderr="simulated CLI crash")
                    return mod.CommandOutput(
                        returncode=0,
                        stdout="Theorem sample_bound: for every natural number n >= 1, n + 0 >= 1.",
                        stderr="",
                    )
                return mod.CommandOutput(returncode=0, stdout=referee_stdout, stderr="")

            return fake_runner

        out_json = self.tmp / "artifacts" / "verdict.json"
        out_md = self.tmp / "artifacts" / "verdict.md"
        code, stdout, stderr = run_cli(
            [
                "run",
                str(self.lean_file),
                "--source-file",
                str(self.source_file),
                "--timeout",
                "45",
                "--format",
                "json",
                "--write-json",
                str(out_json),
                "--write-markdown",
                str(out_md),
            ],
            runner=make_fake_runner(make_verdict_json(status="PASS")),
        )
        self.assertEqual(code, 0, stderr)
        self.assertEqual(len(recorded_calls), 2)

        call1, call2 = recorded_calls
        # Both passes must run in separate, completely empty temporary directories outside the repo/Lean dir.
        self.assertTrue(call1["cwd_exists"])
        self.assertTrue(call2["cwd_exists"])
        self.assertEqual(call1["cwd_entries"], [])
        self.assertEqual(call2["cwd_entries"], [])
        self.assertNotEqual(call1["cwd"], call2["cwd"])
        self.assertNotEqual(call1["cwd"], self.lean_file.parent)
        self.assertNotEqual(call2["cwd"], self.lean_file.parent)
        self.assertEqual(call1["timeout"], 45)
        self.assertEqual(call2["timeout"], 45)

        # Default cross-vendor pair: claude -> codex.
        self.assertEqual(
            call1["cmd"],
            ["claude", "-p", "--permission-mode", "dontAsk", "--allowedTools", ""],
        )
        self.assertEqual(
            call2["cmd"],
            [
                "codex",
                "exec",
                "-s",
                "read-only",
                "--skip-git-repo-check",
                "--ephemeral",
                "-C",
                str(call2["cwd"]),
                "-",
            ],
        )

        # Pass 1 prompt is strictly blind.
        pass1_prompt = str(call1["stdin_text"])
        self.assertNotIn(SAMPLE_SOURCE_STATEMENT, pass1_prompt)
        self.assertNotIn("Secret Problem Conjecture Title", pass1_prompt)
        self.assertIn("theorem sample_bound", pass1_prompt)

        # Pass 2 prompt sees source, Pass 1 back-translation, and Lean spec.
        pass2_prompt = str(call2["stdin_text"])
        self.assertIn(SAMPLE_SOURCE_STATEMENT, pass2_prompt)
        self.assertIn("Theorem sample_bound: for every natural number", pass2_prompt)
        self.assertIn("theorem sample_bound", pass2_prompt)

        # Artifacts written and accepted by `verify`.
        self.assertTrue(out_json.is_file())
        self.assertTrue(out_md.is_file())
        parsed = json.loads(stdout)
        self.assertEqual(parsed["status"], "PASS")
        self.assertTrue(parsed["cross_vendor"])
        verify_code, _, verify_err = run_cli(
            ["verify", str(out_json), "--lean", str(self.lean_file)]
        )
        self.assertEqual(verify_code, 0, verify_err)

        # Exit 1 on FAIL verdict and exit 1 on NEEDS_REVIEW verdict.
        fail_code, _, _ = run_cli(
            [
                "run",
                str(self.lean_file),
                "--source",
                SAMPLE_SOURCE_STATEMENT,
                "--translator",
                "gemini",
                "--referee",
                "gemini",
                "--format",
                "json",
            ],
            runner=make_fake_runner(
                make_verdict_json(
                    status="FAIL",
                    checklist=make_checklist(overrides={"non_vacuity": ("fail", "Vacuous.")}),
                )
            ),
        )
        self.assertEqual(fail_code, 1)
        gemini_call = recorded_calls[2]
        self.assertEqual(gemini_call["cmd"][:4], ["agy", "--mode", "plan", "-p"])
        self.assertIsNone(gemini_call["stdin_text"])

        review_json_out = self.tmp / "review.json"
        review_code, review_stdout, _ = run_cli(
            [
                "run",
                str(self.lean_file),
                "--source",
                SAMPLE_SOURCE_STATEMENT,
                "--translator",
                "claude",
                "--referee",
                "claude",
                "--keep-comments",
                "--format",
                "json",
                "--write-json",
                str(review_json_out),
            ],
            runner=make_fake_runner(
                make_verdict_json(
                    status="NEEDS_REVIEW",
                    checklist=make_checklist(
                        overrides={"boundary_cases": ("unclear", "Needs edge-case check.")}
                    ),
                )
            ),
        )
        self.assertEqual(review_code, 1)
        self.assertFalse(json.loads(review_stdout)["cross_vendor"])
        # Round-trip `--keep-comments` verdict through `verify`.
        verify_keep_code, _, verify_keep_err = run_cli(
            ["verify", str(review_json_out), "--lean", str(self.lean_file)]
        )
        self.assertEqual(verify_keep_code, 1, verify_keep_err)

        # Exit 2 on inconsistent PASS verdict, and do not write invalid artifact.
        invalid_out = self.tmp / "should_not_exist.json"
        inconsistent_code, _, inconsistent_err = run_cli(
            [
                "run",
                str(self.lean_file),
                "--source",
                SAMPLE_SOURCE_STATEMENT,
                "--write-json",
                str(invalid_out),
            ],
            runner=make_fake_runner(
                make_verdict_json(
                    status="PASS",
                    issues=[
                        {
                            "category": "domains",
                            "severity": "blocker",
                            "message": "Domain mismatch.",
                        }
                    ],
                )
            ),
        )
        self.assertEqual(inconsistent_code, 2)
        self.assertIn("Inconsistent PASS", inconsistent_err)
        self.assertFalse(invalid_out.exists())

        # Exit 2 on vendor CLI failure.
        cli_fail_code, _, cli_fail_err = run_cli(
            ["run", str(self.lean_file), "--source", SAMPLE_SOURCE_STATEMENT],
            runner=make_fake_runner(make_verdict_json(status="PASS"), fail_pass1=True),
        )
        self.assertEqual(cli_fail_code, 2)
        self.assertIn("simulated CLI crash", cli_fail_err)

    def test_real_subprocess_runner_executes_in_empty_directory(self) -> None:
        stub_script = self.tmp / "stub_vendor.py"
        stub_script.write_text(
            "import json, os, sys\n"
            "mode = sys.argv[1]\n"
            "cwd_entries = os.listdir(os.getcwd())\n"
            "if cwd_entries:\n"
            "    sys.stderr.write(f'non-empty cwd: {cwd_entries}\\n')\n"
            "    sys.exit(3)\n"
            "prompt = sys.stdin.read() if mode == 'pass1' else sys.argv[2]\n"
            "if mode == 'pass1':\n"
            "    if 'For every natural number' in prompt:\n"
            "        sys.stderr.write('source leaked to pass1\\n')\n"
            "        sys.exit(4)\n"
            "    print('Literal plain-math translation of sample_bound.')\n"
            "else:\n"
            "    print(json.dumps({\n"
            "        'status': 'PASS',\n"
            "        'summary': 'Matches exactly.',\n"
            "        'checklist': [\n"
            "            {'name': d, 'status': 'pass', 'note': 'ok'}\n"
            "            for d in ['quantifiers', 'domains', 'boundary_cases',\n"
            "                      'inequality_direction', 'non_vacuity', 'faithfulness']\n"
            "        ],\n"
            "        'issues': []\n"
            "    }))\n",
            encoding="utf-8",
        )
        stub_adapters = {
            "claude": mod.VendorAdapter(
                name="claude",
                argv_template=(sys.executable, str(stub_script), "pass1"),
                prompt_via_stdin=True,
            ),
            "gemini": mod.VendorAdapter(
                name="gemini",
                argv_template=(sys.executable, str(stub_script), "pass2", "{prompt}"),
                prompt_via_stdin=False,
            ),
        }
        with mock.patch.dict(mod.VENDOR_ADAPTERS, stub_adapters, clear=False):
            code, out, err = run_cli(
                [
                    "run",
                    str(self.lean_file),
                    "--source",
                    SAMPLE_SOURCE_STATEMENT,
                    "--translator",
                    "claude",
                    "--referee",
                    "gemini",
                    "--format",
                    "json",
                ]
            )
        self.assertEqual(code, 0, err)
        payload = json.loads(out)
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["back_translation"], "Literal plain-math translation of sample_bound.")
        self.assertTrue(payload["cross_vendor"])

    def test_empty_stdout_includes_stderr_diagnostic_and_prompts_forbid_tools(self) -> None:
        spec = mod.extract_blind_spec(
            self.lean_file.read_text(encoding="utf-8"), path_label="Sample.lean"
        )
        pass1 = mod.build_backtranslation_prompt(spec)
        pass2 = mod.build_referee_prompt(spec, "back translation", SAMPLE_SOURCE_STATEMENT)
        self.assertIn("Do not invoke any tools", pass1)
        self.assertIn("Do not invoke any tools", pass2)
        self.assertIn("English", pass1)
        self.assertIn("English", pass2)

        def empty_runner(
            cmd: Sequence[str], cwd: Path, stdin_text: str | None, timeout: int
        ) -> mod.CommandOutput:
            return mod.CommandOutput(
                returncode=0,
                stdout="",
                stderr="headless tool permission auto-denied\n",
            )

        with self.assertRaises(mod.VendorRunError) as ctx:
            mod.invoke_vendor("gemini", pass1, runner=empty_runner)
        self.assertIn("produced empty output", str(ctx.exception))
        self.assertIn("headless tool permission auto-denied", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
