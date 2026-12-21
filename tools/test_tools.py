#!/usr/bin/env python3
"""Tests for tools/verify_lean.py, tools/audit_env.lean, and tools/index_formal_conjectures.py."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from unittest import mock
from urllib.parse import parse_qs, urlsplit

import check_prior_art as prior_art
import index_formal_conjectures as indexer
import verify_lean as verifier


def _write_fake_lean(
    directory: pathlib.Path,
    report: dict[str, object] | None,
    *,
    exit_code: int = 0,
    stdout_text: str = "",
    stderr_text: str = "",
    sleep_seconds: float = 0.0,
    version_sleep_seconds: float = 0.0,
    record_argv_path: pathlib.Path | None = None,
    name: str = "fake_lean.py",
) -> pathlib.Path:
    record_path_str = str(record_argv_path) if record_argv_path is not None else None
    script = directory / name
    script.write_text(
        textwrap.dedent(
            f"""\
            #!/usr/bin/env python3
            import json
            import pathlib
            import sys
            import time

            argv = sys.argv[1:]
            if "--version" in argv:
                if {version_sleep_seconds!r} > 0:
                    time.sleep({version_sleep_seconds!r})
                print("Lean (version 4.33.1, fake)")
                raise SystemExit(0)

            if {record_path_str!r} is not None:
                pathlib.Path({record_path_str!r}).write_text(
                    json.dumps(argv), encoding="utf-8"
                )

            if {sleep_seconds!r} > 0:
                time.sleep({sleep_seconds!r})

            if len(argv) < 4 or argv[0] != "--run":
                sys.stderr.write(f"unexpected argv: {{argv!r}}\\n")
                raise SystemExit(2)

            audit_path = pathlib.Path(argv[1])
            target_path = pathlib.Path(argv[2])
            out_path = pathlib.Path(argv[3])
            if not audit_path.is_file() or not target_path.is_file():
                sys.stderr.write("missing audit or target file\\n")
                raise SystemExit(2)

            report = {report!r}
            if report is not None:
                out_path.write_text(json.dumps(report), encoding="utf-8")

            sys.stdout.write({stdout_text!r})
            sys.stderr.write({stderr_text!r})
            raise SystemExit({exit_code})
            """
        ),
        encoding="utf-8",
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return script


def _write_fake_lake(directory: pathlib.Path, record_argv_path: pathlib.Path) -> pathlib.Path:
    script = directory / "fake_lake.py"
    script.write_text(
        textwrap.dedent(
            f"""\
            #!/usr/bin/env python3
            import json
            import pathlib
            import subprocess
            import sys

            argv = sys.argv[1:]
            if len(argv) < 2 or argv[0] != "env":
                sys.stderr.write(f"unexpected lake argv: {{argv!r}}\\n")
                raise SystemExit(2)
            if "--version" not in argv:
                pathlib.Path({str(record_argv_path)!r}).write_text(
                    json.dumps(argv), encoding="utf-8"
                )
            proc = subprocess.run(argv[1:], check=False)
            raise SystemExit(proc.returncode)
            """
        ),
        encoding="utf-8",
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return script


def _clean_report(
    *,
    imports: list[str] | None = None,
    theorems: list[str] | None = None,
    types: dict[str, str] | None = None,
    axioms: dict[str, list[str]] | None = None,
    local_disallowed_axioms: dict[str, list[str]] | None = None,
    missing_requested: list[str] | None = None,
    compile_ok: bool = True,
    has_sorry_warning: bool = False,
) -> dict[str, object]:
    thms = ["ok"] if theorems is None else theorems
    return {
        "imports": imports or [],
        "broad_imports": [m for m in (imports or []) if m in verifier.BROAD_IMPORTS],
        "compile_ok": compile_ok,
        "has_sorry_warning": has_sorry_warning,
        "theorems": thms,
        "types": {"ok": "True"} if types is None else types,
        "axioms": {"ok": ["propext", "Classical.choice", "Quot.sound"]} if axioms is None else axioms,
        "local_disallowed_axioms": local_disallowed_axioms or {},
        "missing_requested": missing_requested or [],
        "messages": [],
    }


class VerifyLeanTests(unittest.TestCase):
    def test_accepts_standard_axioms_and_reports_types(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "sample.lean"
            lean_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            argv_log = root / "argv.json"
            fake_lean = _write_fake_lean(root, _clean_report(), record_argv_path=argv_log)

            res = verifier.verify_file(lean_file, lean_bin=str(fake_lean), standalone=True)
            self.assertTrue(res.passed)
            self.assertEqual(res.mode, "standalone")
            self.assertEqual(res.types, {"ok": "True"})
            self.assertEqual(res.axioms, {"ok": ["propext", "Classical.choice", "Quot.sound"]})
            recorded = json.loads(argv_log.read_text(encoding="utf-8"))
            self.assertEqual(recorded[0], "--run")
            self.assertTrue(recorded[1].endswith("audit_env.lean"))
            self.assertEqual(pathlib.Path(recorded[2]), lean_file.resolve())

    def test_rejects_sorry_compiler_and_local_disallowed_axioms_and_sorry_warnings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "sample.lean"
            lean_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            sorry_lean = _write_fake_lean(
                root,
                _clean_report(
                    axioms={"ok": ["propext", "sorryAx"]},
                    local_disallowed_axioms={"ok": ["sorryAx"]},
                ),
            )
            res_sorry = verifier.verify_file(lean_file, lean_bin=str(sorry_lean), standalone=True)
            self.assertFalse(res_sorry.passed)
            self.assertEqual(res_sorry.disallowed_axioms, {"ok": ["sorryAx"]})

            native_lean = _write_fake_lean(
                root,
                _clean_report(
                    axioms={"ok": ["Lean.ofReduceBool", "Lean.trustCompiler"]},
                    local_disallowed_axioms={"ok": ["Lean.ofReduceBool", "Lean.trustCompiler"]},
                ),
            )
            res_native = verifier.verify_file(lean_file, lean_bin=str(native_lean), standalone=True)
            self.assertFalse(res_native.passed)
            self.assertEqual(
                res_native.disallowed_axioms,
                {"ok": ["Lean.ofReduceBool", "Lean.trustCompiler"]},
            )

            inst_lean = _write_fake_lean(
                root,
                _clean_report(
                    local_disallowed_axioms={"instNonemptyFalse": ["sorryAx"]},
                ),
            )
            res_inst = verifier.verify_file(lean_file, lean_bin=str(inst_lean), standalone=True)
            self.assertFalse(res_inst.passed)
            self.assertEqual(res_inst.disallowed_axioms, {"instNonemptyFalse": ["sorryAx"]})

            warn_lean = _write_fake_lean(root, _clean_report(has_sorry_warning=True))
            res_warn = verifier.verify_file(lean_file, lean_bin=str(warn_lean), standalone=True)
            self.assertFalse(res_warn.passed)
            self.assertTrue(any("sorry" in e for e in res_warn.errors))

    def test_rejects_broad_mathlib_and_formal_conjectures_util_unless_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "broad.lean"
            lean_file.write_text("import Mathlib\ntheorem ok : True := trivial\n", encoding="utf-8")

            for mod in ("Mathlib", "FormalConjecturesUtil"):
                argv_log = root / f"argv_{mod}.json"
                blocked_lean = _write_fake_lean(
                    root,
                    _clean_report(imports=[mod], compile_ok=False),
                    exit_code=1,
                    record_argv_path=argv_log,
                )
                blocked = verifier.verify_file(lean_file, lean_bin=str(blocked_lean), standalone=True)
                self.assertFalse(blocked.passed)
                self.assertEqual(blocked.broad_imports, (mod,))

                allowed_lean = _write_fake_lean(
                    root,
                    _clean_report(imports=[mod], axioms={"ok": []}),
                    record_argv_path=argv_log,
                )
                allowed = verifier.verify_file(
                    lean_file,
                    lean_bin=str(allowed_lean),
                    allow_broad_mathlib=True,
                    standalone=True,
                )
                self.assertTrue(allowed.passed)
                self.assertIn("--allow-broad-mathlib", json.loads(argv_log.read_text(encoding="utf-8")))

    def test_enforces_no_theorems_nonzero_exit_missing_reports_and_theorem_flag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "defs_only.lean"
            lean_file.write_text("def x : Nat := 1\n", encoding="utf-8")

            empty_lean = _write_fake_lean(root, _clean_report(theorems=[], types={}, axioms={}))
            res_default = verifier.verify_file(lean_file, lean_bin=str(empty_lean), standalone=True)
            self.assertTrue(res_default.passed)

            res_required = verifier.verify_file(
                lean_file, lean_bin=str(empty_lean), allow_no_theorems=False, standalone=True
            )
            self.assertFalse(res_required.passed)

            buf_default = io.StringIO()
            with contextlib.redirect_stdout(buf_default):
                rc_default = verifier.main(
                    ["--standalone", "--lean-bin", str(empty_lean), "--json", str(lean_file)]
                )
            self.assertEqual(rc_default, 0)
            self.assertTrue(json.loads(buf_default.getvalue())["passed"])

            buf_required = io.StringIO()
            with contextlib.redirect_stdout(buf_required):
                rc_required = verifier.main(
                    [
                        "--standalone",
                        "--require-theorems",
                        "--lean-bin",
                        str(empty_lean),
                        "--json",
                        str(lean_file),
                    ]
                )
            self.assertEqual(rc_required, 1)
            self.assertFalse(json.loads(buf_required.getvalue())["passed"])

            nonzero_lean = _write_fake_lean(root, _clean_report(), exit_code=1)
            res_nonzero = verifier.verify_file(lean_file, lean_bin=str(nonzero_lean), standalone=True)
            self.assertFalse(res_nonzero.passed)

            missing_lean = _write_fake_lean(
                root, _clean_report(theorems=["ok"], axioms={}, missing_requested=["ok"])
            )
            res_missing = verifier.verify_file(lean_file, lean_bin=str(missing_lean), standalone=True)
            self.assertFalse(res_missing.passed)
            self.assertEqual(res_missing.missing_axiom_reports, ("ok",))

            no_report_lean = _write_fake_lean(root, None, exit_code=0)
            res_no_report = verifier.verify_file(lean_file, lean_bin=str(no_report_lean), standalone=True)
            self.assertFalse(res_no_report.passed)

            argv_log = root / "thm_argv.json"
            thm_lean = _write_fake_lean(
                root,
                _clean_report(theorems=["chosen"], types={"chosen": "True"}, axioms={"chosen": []}),
                record_argv_path=argv_log,
            )
            res_thm = verifier.verify_file(
                lean_file, theorems=["chosen"], lean_bin=str(thm_lean), standalone=True
            )
            self.assertTrue(res_thm.passed)
            self.assertEqual(res_thm.theorems, ("chosen",))
            recorded = json.loads(argv_log.read_text(encoding="utf-8"))
            self.assertIn("--theorem", recorded)
            self.assertIn("chosen", recorded)

    def test_detects_lake_mode_handles_errors_and_cli_exit_status(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            lean_file = root / "Demo.lean"
            lean_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            lake_log = root / "lake_argv.json"
            fake_lake = _write_fake_lake(root, lake_log)
            fake_lean = _write_fake_lean(root, _clean_report())

            res_lake = verifier.verify_file(
                lean_file, lean_bin=str(fake_lean), lake_bin=str(fake_lake)
            )
            self.assertTrue(res_lake.passed)
            self.assertEqual(res_lake.mode, "lake")
            lake_argv = json.loads(lake_log.read_text(encoding="utf-8"))
            self.assertEqual(lake_argv[0], "env")
            self.assertEqual(lake_argv[1], str(fake_lean))

            # Timeout and OSError are caught and reported cleanly.
            slow_lean = _write_fake_lean(root, _clean_report(), sleep_seconds=2.0)
            res_timeout = verifier.verify_file(
                lean_file, lean_bin=str(slow_lean), standalone=True, timeout_seconds=1
            )
            self.assertFalse(res_timeout.passed)
            self.assertTrue(any("timed out" in e for e in res_timeout.errors))

            res_oserr = verifier.verify_file(
                lean_file, lean_bin=str(root / "no_such_lean"), standalone=True
            )
            self.assertFalse(res_oserr.passed)
            self.assertTrue(any("failed to run" in e for e in res_oserr.errors))

            # CLI exit codes and JSON output.
            buf_ok = io.StringIO()
            with contextlib.redirect_stdout(buf_ok):
                rc_ok = verifier.main(["--standalone", "--json", "--lean-bin", str(fake_lean), str(lean_file)])
            self.assertEqual(rc_ok, 0)
            payload_ok = json.loads(buf_ok.getvalue())
            self.assertTrue(payload_ok["passed"])

            bad_lean = _write_fake_lean(
                root, _clean_report(local_disallowed_axioms={"ok": ["sorryAx"]})
            )
            buf_fail = io.StringIO()
            with contextlib.redirect_stdout(buf_fail):
                rc_fail = verifier.main(["--standalone", "--json", "--lean-bin", str(bad_lean), str(lean_file)])
            self.assertEqual(rc_fail, 1)
            payload_fail = json.loads(buf_fail.getvalue())
            self.assertFalse(payload_fail["passed"])

    def test_compiled_mode_batches_fresh_and_falls_back_for_stale_unbuilt_synthetic_and_standalone(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            proj = root / "proj"
            demo_dir = proj / "Demo"
            demo_dir.mkdir(parents=True)
            (proj / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")

            clean_file = demo_dir / "Clean.lean"
            stale_file = demo_dir / "Stale.lean"
            unbuilt_file = demo_dir / "Unbuilt.lean"
            synth_file = demo_dir / "Synthetic.lean"
            standalone_file = root / "Standalone.lean"
            for f in (clean_file, stale_file, unbuilt_file, synth_file, standalone_file):
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            # Create .olean + .trace for Clean, Stale, Synthetic (NOT Unbuilt).
            lib_dir = proj / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)
            for stem in ("Clean", "Stale", "Synthetic"):
                (lib_dir / f"{stem}.olean").write_bytes(b"fake-olean")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": stem == "Synthetic", "log": []}),
                    encoding="utf-8",
                )

            log_path = root / "calls.jsonl"
            fake_lean = root / "fake_batch_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, sys
                    argv = sys.argv[1:]
                    log = pathlib.Path({str(log_path)!r})
                    with log.open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps({{"tool": "lean", "argv": argv}}) + "\\n")
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-batch)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        out_path = pathlib.Path(argv[4])
                        results = {{}}
                        for item in manifest:
                            f = item["file"]
                            if item["module"] == "Demo.Synthetic":
                                results[f] = {{"fallback_to_source": True}}
                            else:
                                results[f] = {{
                                    "imports": [],
                                    "broad_imports": [],
                                    "compile_ok": True,
                                    "has_sorry_warning": False,
                                    "theorems": ["ok"],
                                    "types": {{"ok": "True"}},
                                    "axioms": {{"ok": ["propext"]}},
                                    "local_disallowed_axioms": {{}},
                                    "missing_requested": [],
                                    "messages": [],
                                    "fallback_to_source": False,
                                }}
                        out_path.write_text(json.dumps({{"results": results}}), encoding="utf-8")
                        raise SystemExit(0)
                    if len(argv) >= 4 and argv[0] == "--run":
                        out_path = pathlib.Path(argv[3])
                        out_path.write_text(json.dumps({{
                            "imports": [],
                            "broad_imports": [],
                            "compile_ok": True,
                            "has_sorry_warning": False,
                            "theorems": ["ok"],
                            "types": {{"ok": "True"}},
                            "axioms": {{"ok": ["propext"]}},
                            "local_disallowed_axioms": {{}},
                            "missing_requested": [],
                            "messages": [],
                        }}), encoding="utf-8")
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_batch_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, subprocess, sys
                    argv = sys.argv[1:]
                    log = pathlib.Path({str(log_path)!r})
                    with log.open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps({{"tool": "lake", "argv": argv}}) + "\\n")
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        mods = argv[2:]
                        raise SystemExit(3 if "Demo.Stale" in mods else 0)
                    if len(argv) >= 2 and argv[0] == "env":
                        proc = subprocess.run(argv[1:], check=False)
                        raise SystemExit(proc.returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            files = [unbuilt_file, clean_file, stale_file, standalone_file, synth_file]
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = verifier.main([
                    "--compiled",
                    "--jobs",
                    "2",
                    "--json",
                    "--lean-bin",
                    str(fake_lean),
                    "--lake-bin",
                    str(fake_lake),
                    *[str(p) for p in files],
                ])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertTrue(payload["passed"])
            res = payload["results"]
            self.assertEqual([r["file"] for r in res], [str(p) for p in files])
            self.assertEqual(
                [r["mode"] for r in res],
                ["lake", "lake-compiled", "lake", "standalone", "lake"],
            )

    def test_compiled_mode_splits_on_batch_collision_and_isolates_per_file_verdicts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            demo_dir = root / "Demo"
            demo_dir.mkdir()
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            file_a = demo_dir / "A.lean"
            file_b = demo_dir / "B.lean"
            file_a.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            file_b.write_text("theorem bad : False := sorry\n", encoding="utf-8")

            lib_dir = root / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)
            for stem in ("A", "B"):
                (lib_dir / f"{stem}.olean").write_bytes(b"fake")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": False, "log": []}), encoding="utf-8"
                )

            fake_lean = root / "fake_collide_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import json, pathlib, sys
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-collide)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        out_path = pathlib.Path(argv[4])
                        if len(manifest) > 1:
                            out_path.write_text(
                                json.dumps({"batch_error": "environment already contains 'dup'", "results": {}}),
                                encoding="utf-8",
                            )
                            raise SystemExit(3)
                        item = manifest[0]
                        is_b = item["module"] == "Demo.B"
                        out_path.write_text(json.dumps({
                            "results": {
                                item["file"]: {
                                    "imports": [],
                                    "broad_imports": [],
                                    "compile_ok": True,
                                    "has_sorry_warning": is_b,
                                    "theorems": ["bad" if is_b else "ok"],
                                    "types": {"bad": "False"} if is_b else {"ok": "True"},
                                    "axioms": {"bad": ["sorryAx"]} if is_b else {"ok": []},
                                    "local_disallowed_axioms": {"bad": ["sorryAx"]} if is_b else {},
                                    "missing_requested": [],
                                    "messages": [],
                                    "fallback_to_source": False,
                                }
                            }
                        }), encoding="utf-8")
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_collide_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import subprocess, sys
                    argv = sys.argv[1:]
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        raise SystemExit(0)
                    if len(argv) >= 2 and argv[0] == "env":
                        raise SystemExit(subprocess.run(argv[1:], check=False).returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            results = verifier.verify_files(
                [file_a, file_b],
                compiled=True,
                lean_bin=str(fake_lean),
                lake_bin=str(fake_lake),
            )
            self.assertEqual(len(results), 2)
            self.assertTrue(results[0].passed)
            self.assertEqual(results[0].mode, "lake-compiled")
            self.assertFalse(results[1].passed)
            self.assertEqual(results[1].mode, "lake-compiled")
            self.assertEqual(results[1].disallowed_axioms, {"bad": ["sorryAx"]})

    def test_compiled_mode_falls_back_immediately_on_non_collision_batch_crash(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            demo_dir = root / "Demo"
            demo_dir.mkdir()
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            files = []
            lib_dir = root / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)
            for stem in ("A", "B", "C", "D"):
                f = demo_dir / f"{stem}.lean"
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                files.append(f)
                (lib_dir / f"{stem}.olean").write_bytes(b"fake")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": False, "log": []}), encoding="utf-8"
                )

            batch_calls_log = root / "batch_calls.jsonl"
            fake_lean = root / "fake_crash_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, sys
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-crash)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        with pathlib.Path({str(batch_calls_log)!r}).open("a", encoding="utf-8") as fh:
                            fh.write("batch\\n")
                        # Simulate non-OOM uncaught crash (e.g., SIGSEGV) with no output JSON.
                        raise SystemExit(139)
                    if len(argv) >= 4 and argv[0] == "--run":
                        pathlib.Path(argv[3]).write_text(json.dumps({{
                            "imports": [],
                            "broad_imports": [],
                            "compile_ok": True,
                            "has_sorry_warning": False,
                            "theorems": ["ok"],
                            "types": {{"ok": "True"}},
                            "axioms": {{"ok": []}},
                            "local_disallowed_axioms": {{}},
                            "missing_requested": [],
                            "messages": [],
                        }}), encoding="utf-8")
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_crash_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import subprocess, sys
                    argv = sys.argv[1:]
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        raise SystemExit(0)
                    if len(argv) >= 2 and argv[0] == "env":
                        raise SystemExit(subprocess.run(argv[1:], check=False).returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            results = verifier.verify_files(
                files, compiled=True, lean_bin=str(fake_lean), lake_bin=str(fake_lake)
            )
            self.assertTrue(all(r.passed and r.mode == "lake" for r in results))
            # Non-collision crash must NOT bisect into recursive batch retries.
            self.assertEqual(len(batch_calls_log.read_text(encoding="utf-8").splitlines()), 1)

    def test_parallel_jobs_preserves_order_and_rejects_invalid_jobs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            files = []
            for idx in range(3):
                p = root / f"f{idx}.lean"
                p.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                files.append(p)
            fake_lean = _write_fake_lean(root, _clean_report(), sleep_seconds=0.05)
            results = verifier.verify_files(
                files, standalone=True, jobs=3, lean_bin=str(fake_lean)
            )
            self.assertEqual([r.file for r in results], [str(p) for p in files])
            self.assertTrue(all(r.passed for r in results))

            with self.assertRaises(ValueError):
                verifier.verify_files(files, standalone=True, jobs=0, lean_bin=str(fake_lean))
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    verifier.main(["--jobs", "0", str(files[0])])
                self.assertEqual(cm.exception.code, 2)

    def test_compiled_mode_chunks_into_bounded_batches_and_rejects_invalid_batch_size(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            demo_dir = root / "Demo"
            demo_dir.mkdir()
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            lib_dir = root / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)

            files = []
            for idx in range(5):
                stem = f"M{idx}"
                f = demo_dir / f"{stem}.lean"
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                files.append(f)
                (lib_dir / f"{stem}.olean").write_bytes(b"fake")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": False, "log": []}), encoding="utf-8"
                )

            batches_log = root / "batches.jsonl"
            fake_lean = root / "fake_chunk_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, sys
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-chunk)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        with pathlib.Path({str(batches_log)!r}).open("a", encoding="utf-8") as fh:
                            fh.write(json.dumps([item["module"] for item in manifest]) + "\\n")
                        results = {{}}
                        for item in manifest:
                            results[item["file"]] = {{
                                "imports": [],
                                "broad_imports": [],
                                "compile_ok": True,
                                "has_sorry_warning": False,
                                "theorems": ["ok"],
                                "types": {{"ok": "True"}},
                                "axioms": {{"ok": []}},
                                "local_disallowed_axioms": {{}},
                                "missing_requested": [],
                                "messages": [],
                                "fallback_to_source": False,
                            }}
                        pathlib.Path(argv[4]).write_text(
                            json.dumps({{"results": results}}), encoding="utf-8"
                        )
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_chunk_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import subprocess, sys
                    argv = sys.argv[1:]
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        raise SystemExit(0)
                    if len(argv) >= 2 and argv[0] == "env":
                        raise SystemExit(subprocess.run(argv[1:], check=False).returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = verifier.main([
                    "--compiled",
                    "--compiled-batch-size",
                    "2",
                    "--json",
                    "--lean-bin",
                    str(fake_lean),
                    "--lake-bin",
                    str(fake_lake),
                    *[str(p) for p in files],
                ])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertTrue(payload["passed"])
            self.assertEqual([r["file"] for r in payload["results"]], [str(p) for p in files])
            self.assertTrue(all(r["mode"] == "lake-compiled" for r in payload["results"]))

            recorded_batches = [
                json.loads(line)
                for line in batches_log.read_text(encoding="utf-8").splitlines()
            ]
            self.assertEqual(
                recorded_batches,
                [["Demo.M0", "Demo.M1"], ["Demo.M2", "Demo.M3"], ["Demo.M4"]],
            )

            with self.assertRaises(ValueError):
                verifier.verify_files(
                    files, compiled=True, compiled_batch_size=0, lean_bin=str(fake_lean), lake_bin=str(fake_lake)
                )
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    verifier.main(["--compiled", "--compiled-batch-size", "0", str(files[0])])
                self.assertEqual(cm.exception.code, 2)

    def test_compiled_batch_timeout_bisects_and_isolates_slow_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            demo_dir = root / "Demo"
            demo_dir.mkdir()
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            lib_dir = root / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)

            fast_a = demo_dir / "FastA.lean"
            slow = demo_dir / "Slow.lean"
            fast_b = demo_dir / "FastB.lean"
            for stem, f in (("FastA", fast_a), ("Slow", slow), ("FastB", fast_b)):
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                (lib_dir / f"{stem}.olean").write_bytes(b"fake")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": False, "log": []}), encoding="utf-8"
                )

            source_calls_log = root / "source_calls.jsonl"
            fake_lean = root / "fake_timeout_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, sys, time
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-timeout)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        if any(item["module"] == "Demo.Slow" for item in manifest):
                            time.sleep(2.5)
                            raise SystemExit(0)
                        results = {{}}
                        for item in manifest:
                            results[item["file"]] = {{
                                "imports": [],
                                "broad_imports": [],
                                "compile_ok": True,
                                "has_sorry_warning": False,
                                "theorems": ["ok"],
                                "types": {{"ok": "True"}},
                                "axioms": {{"ok": []}},
                                "local_disallowed_axioms": {{}},
                                "missing_requested": [],
                                "messages": [],
                                "fallback_to_source": False,
                            }}
                        pathlib.Path(argv[4]).write_text(
                            json.dumps({{"results": results}}), encoding="utf-8"
                        )
                        raise SystemExit(0)
                    if len(argv) >= 4 and argv[0] == "--run":
                        with pathlib.Path({str(source_calls_log)!r}).open("a", encoding="utf-8") as fh:
                            fh.write(argv[2] + "\\n")
                        pathlib.Path(argv[3]).write_text(json.dumps({{
                            "imports": [],
                            "broad_imports": [],
                            "compile_ok": True,
                            "has_sorry_warning": False,
                            "theorems": ["ok"],
                            "types": {{"ok": "True"}},
                            "axioms": {{"ok": []}},
                            "local_disallowed_axioms": {{}},
                            "missing_requested": [],
                            "messages": [],
                        }}), encoding="utf-8")
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_timeout_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import subprocess, sys
                    argv = sys.argv[1:]
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        raise SystemExit(0)
                    if len(argv) >= 2 and argv[0] == "env":
                        raise SystemExit(subprocess.run(argv[1:], check=False).returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            # Default compiled mode: FastA stays lake-compiled; only Slow falls back to lake source.
            res_default = verifier.verify_files(
                [fast_a, slow],
                compiled=True,
                timeout_seconds=1,
                lean_bin=str(fake_lean),
                lake_bin=str(fake_lake),
            )
            self.assertEqual([(r.passed, r.mode) for r in res_default], [(True, "lake-compiled"), (True, "lake")])
            self.assertEqual(len(source_calls_log.read_text(encoding="utf-8").splitlines()), 1)

            # require_compiled=True: FastA & FastB pass in lake-compiled; Slow fails fast with zero source fallback.
            source_calls_log.unlink()
            res_req = verifier.verify_files(
                [fast_a, slow, fast_b],
                require_compiled=True,
                timeout_seconds=1,
                lean_bin=str(fake_lean),
                lake_bin=str(fake_lake),
            )
            self.assertEqual(
                [(r.passed, r.mode) for r in res_req],
                [(True, "lake-compiled"), (False, "lake-compiled"), (True, "lake-compiled")],
            )
            self.assertTrue(any("timed out" in e for e in res_req[1].errors))
            self.assertFalse(source_calls_log.exists())

    def test_compiled_batch_oom_or_signal_bisects_and_isolates_crashing_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            demo_dir = root / "Demo"
            demo_dir.mkdir()
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            lib_dir = root / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)

            files = []
            for stem in ("ModA", "ModB", "ModC", "ModD"):
                f = demo_dir / f"{stem}.lean"
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                (lib_dir / f"{stem}.olean").write_bytes(b"fake")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": False, "log": []}), encoding="utf-8"
                )
                files.append(f)

            fake_lean = root / "fake_oom_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import json, os, pathlib, signal, sys
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.35.0, fake-oom)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        mode = os.environ.get("FAKE_OOM_MODE", "exit137_gt2")
                        if mode == "exit137_gt2" and len(manifest) > 2:
                            raise SystemExit(137)
                        if mode == "sigkill_gt2" and len(manifest) > 2:
                            os.kill(os.getpid(), signal.SIGKILL)
                        if mode == "single_137" and any(item["module"] == "Demo.ModB" for item in manifest):
                            raise SystemExit(137)
                        results = {}
                        for item in manifest:
                            results[item["file"]] = {
                                "imports": [],
                                "broad_imports": [],
                                "compile_ok": True,
                                "has_sorry_warning": False,
                                "theorems": ["ok"],
                                "types": {"ok": "True"},
                                "axioms": {"ok": []},
                                "local_disallowed_axioms": {},
                                "missing_requested": [],
                                "messages": [],
                                "fallback_to_source": False,
                            }
                        pathlib.Path(argv[4]).write_text(
                            json.dumps({"results": results}), encoding="utf-8"
                        )
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_oom_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    """\
                    #!/usr/bin/env python3
                    import os, subprocess, sys
                    argv = sys.argv[1:]
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        raise SystemExit(0)
                    if len(argv) >= 2 and argv[0] == "env":
                        os.execv(argv[1], argv[1:])
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            for mode in ("exit137_gt2", "sigkill_gt2"):
                with mock.patch.dict(os.environ, {"FAKE_OOM_MODE": mode}):
                    res = verifier.verify_files(
                        files,
                        require_compiled=True,
                        compiled_batch_size=4,
                        lean_bin=str(fake_lean),
                        lake_bin=str(fake_lake),
                    )
                self.assertEqual([(r.passed, r.mode) for r in res], [(True, "lake-compiled")] * 4)

            with mock.patch.dict(os.environ, {"FAKE_OOM_MODE": "single_137"}):
                res_fail = verifier.verify_files(
                    files,
                    require_compiled=True,
                    compiled_batch_size=4,
                    lean_bin=str(fake_lean),
                    lake_bin=str(fake_lake),
                )
            self.assertEqual(
                [(r.passed, r.mode) for r in res_fail],
                [
                    (True, "lake-compiled"),
                    (False, "lake-compiled"),
                    (True, "lake-compiled"),
                    (True, "lake-compiled"),
                ],
            )
            self.assertTrue(any("137" in e for e in res_fail[1].errors))

    def test_require_compiled_fails_fast_without_source_fallback_and_keeps_standalone_working(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            proj = root / "proj"
            demo_dir = proj / "Demo"
            demo_dir.mkdir(parents=True)
            (proj / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")

            clean_file = demo_dir / "Clean.lean"
            stale_file = demo_dir / "Stale.lean"
            unbuilt_file = demo_dir / "Unbuilt.lean"
            synth_file = demo_dir / "Synthetic.lean"
            standalone_file = root / "Standalone.lean"
            for f in (clean_file, stale_file, unbuilt_file, synth_file, standalone_file):
                f.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            lib_dir = proj / ".lake" / "build" / "lib" / "lean" / "Demo"
            lib_dir.mkdir(parents=True)
            for stem in ("Clean", "Stale", "Synthetic"):
                (lib_dir / f"{stem}.olean").write_bytes(b"fake-olean")
                (lib_dir / f"{stem}.trace").write_text(
                    json.dumps({"synthetic": stem == "Synthetic", "log": []}),
                    encoding="utf-8",
                )

            calls_log = root / "req_calls.jsonl"
            fake_lean = root / "fake_req_lean.py"
            fake_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, sys
                    argv = sys.argv[1:]
                    with pathlib.Path({str(calls_log)!r}).open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps({{"tool": "lean", "argv": argv}}) + "\\n")
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-req)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        manifest = json.loads(pathlib.Path(argv[3]).read_text(encoding="utf-8"))
                        results = {{}}
                        for item in manifest:
                            if item["module"] == "Demo.Synthetic":
                                results[item["file"]] = {{"fallback_to_source": True}}
                            else:
                                results[item["file"]] = {{
                                    "imports": [],
                                    "broad_imports": [],
                                    "compile_ok": True,
                                    "has_sorry_warning": False,
                                    "theorems": ["ok"],
                                    "types": {{"ok": "True"}},
                                    "axioms": {{"ok": ["propext"]}},
                                    "local_disallowed_axioms": {{}},
                                    "missing_requested": [],
                                    "messages": [],
                                    "fallback_to_source": False,
                                }}
                        pathlib.Path(argv[4]).write_text(
                            json.dumps({{"results": results}}), encoding="utf-8"
                        )
                        raise SystemExit(0)
                    if len(argv) >= 4 and argv[0] == "--run":
                        pathlib.Path(argv[3]).write_text(json.dumps({{
                            "imports": [],
                            "broad_imports": [],
                            "compile_ok": True,
                            "has_sorry_warning": False,
                            "theorems": ["ok"],
                            "types": {{"ok": "True"}},
                            "axioms": {{"ok": []}},
                            "local_disallowed_axioms": {{}},
                            "missing_requested": [],
                            "messages": [],
                        }}), encoding="utf-8")
                        raise SystemExit(0)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            fake_lake = root / "fake_req_lake.py"
            fake_lake.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import json, pathlib, subprocess, sys
                    argv = sys.argv[1:]
                    with pathlib.Path({str(calls_log)!r}).open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps({{"tool": "lake", "argv": argv}}) + "\\n")
                    if len(argv) >= 2 and argv[0] == "build" and argv[1] == "--no-build":
                        mods = argv[2:]
                        raise SystemExit(3 if "Demo.Stale" in mods else 0)
                    if len(argv) >= 2 and argv[0] == "env":
                        raise SystemExit(subprocess.run(argv[1:], check=False).returncode)
                    raise SystemExit(2)
                    """
                ),
                encoding="utf-8",
            )
            fake_lake.chmod(fake_lake.stat().st_mode | stat.S_IXUSR)

            files = [unbuilt_file, clean_file, stale_file, standalone_file, synth_file]
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                # --require-compiled implies --compiled without needing to pass --compiled explicitly.
                rc = verifier.main([
                    "--require-compiled",
                    "--json",
                    "--lean-bin",
                    str(fake_lean),
                    "--lake-bin",
                    str(fake_lake),
                    *[str(p) for p in files],
                ])
            self.assertEqual(rc, 1)
            payload = json.loads(buf.getvalue())
            self.assertFalse(payload["passed"])
            res = payload["results"]
            self.assertEqual([r["file"] for r in res], [str(p) for p in files])
            self.assertEqual(
                [(r["passed"], r["mode"]) for r in res],
                [
                    (False, "lake-compiled"),
                    (True, "lake-compiled"),
                    (False, "lake-compiled"),
                    (True, "standalone"),
                    (False, "lake-compiled"),
                ],
            )
            self.assertTrue(any("missing" in e for e in res[0]["errors"]))
            self.assertTrue(any("stale" in e for e in res[2]["errors"]))
            self.assertTrue(any("fallback" in e for e in res[4]["errors"]))

            # Verify zero Lake source-mode calls occurred; only Standalone.lean ran in source mode.
            logged = [json.loads(line) for line in calls_log.read_text(encoding="utf-8").splitlines()]
            source_lean_targets = [
                entry["argv"][2]
                for entry in logged
                if entry["tool"] == "lean"
                and len(entry["argv"]) >= 4
                and entry["argv"][0] == "--run"
                and entry["argv"][2] != "--compiled-batch"
            ]
            self.assertEqual(source_lean_targets, [str(standalone_file.resolve())])

            # Non-collision, non-OOM compiled batch crash under require_compiled fails fast without bisection or source fallback.
            crash_log = root / "req_crash_log.txt"
            crash_lean = root / "fake_req_crash_lean.py"
            crash_lean.write_text(
                textwrap.dedent(
                    f"""\
                    #!/usr/bin/env python3
                    import pathlib, sys
                    argv = sys.argv[1:]
                    if "--version" in argv:
                        print("Lean (version 4.33.1, fake-crash)")
                        raise SystemExit(0)
                    if len(argv) >= 5 and argv[0] == "--run" and argv[2] == "--compiled-batch":
                        with pathlib.Path({str(crash_log)!r}).open("a", encoding="utf-8") as fh:
                            fh.write("batch\\n")
                        raise SystemExit(139)
                    with pathlib.Path({str(crash_log)!r}).open("a", encoding="utf-8") as fh:
                        fh.write("source\\n")
                    raise SystemExit(0)
                    """
                ),
                encoding="utf-8",
            )
            crash_lean.chmod(crash_lean.stat().st_mode | stat.S_IXUSR)
            res_crash = verifier.verify_files(
                [clean_file, synth_file],
                require_compiled=True,
                lean_bin=str(crash_lean),
                lake_bin=str(fake_lake),
            )
            self.assertEqual(
                [(r.passed, r.mode) for r in res_crash],
                [(False, "lake-compiled"), (False, "lake-compiled")],
            )
            self.assertTrue(all(any("139" in e for e in r.errors) for r in res_crash))
            self.assertEqual(crash_log.read_text(encoding="utf-8").splitlines(), ["batch"])

            # --require-compiled cannot be combined with --standalone.
            with self.assertRaises(ValueError):
                verifier.verify_files(
                    [clean_file], standalone=True, require_compiled=True, lean_bin=str(fake_lean)
                )
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    verifier.main(["--require-compiled", "--standalone", str(clean_file)])
                self.assertEqual(cm.exception.code, 2)


@unittest.skipUnless(shutil.which("lean") is not None, "real Lean binary not installed")
class RealLeanVerifierTests(unittest.TestCase):
    def test_real_lean_accepts_clean_and_rejects_all_bypasses(self) -> None:
        cases: dict[str, tuple[bool, str]] = {
            "clean": (
                True,
                "@[simp] theorem αResult : True := trivial\ntheorem foo' : 1 = 1 := rfl\n",
            ),
            "sorry_comment_clean": (
                True,
                "/-- A proof by `sorry` settles nothing. -/\n"
                "-- sorry is allowed in comments and strings\n"
                'def msg : String := "sorry"\n'
                'def rawClean : String := r"\\"\n'
                'def rawHashClean : String := r#"""#\n'
                "def anonClean : Char × Nat := ⟨'\"', 0⟩\n"
                "def escapedQuoteClean : List Char := ['\\'', '\"']\n"
                "def interpClean : String := s!\"{s!\"{'\"'}\"}\"\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_even_in_comment_rejected": (
                False,
                "-- warn.sorry is unconditionally forbidden\n"
                "theorem ok : True := trivial\n",
            ),
            "info_eval_sorry_text_clean": (
                True,
                '#eval IO.println "declaration uses \'sorry\'"\n'
                "theorem ok : True := trivial\n",
            ),
            "spoof_eval": (
                False,
                "theorem foo : False := sorry\n#eval IO.println \"'foo' does not depend on any axioms\"\n",
            ),
            "head_q": (
                False,
                "namespace List\ntheorem head?_bad : False := sorry\nend List\n",
            ),
            "nonrec": (False, "nonrec theorem bad : False := sorry\n"),
            "set_option_in": (False, "set_option maxHeartbeats 400000 in theorem bad : False := sorry\n"),
            "warn_sorry_false_example": (
                False,
                "set_option warn.sorry false in example : False := by admit\ntheorem ok : True := trivial\n",
            ),
            "warn_sorry_guillemet": (
                False,
                "set_option «warn».«sorry» false in example : False := by admit\ntheorem ok : True := trivial\n",
            ),
            "warn_sorry_after_raw_backslash": (
                False,
                'def s : String := r"\\"\n'
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_after_raw_hash": (
                False,
                'def s : String := r#"""#\n'
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_after_anon_ctor_char": (
                False,
                "def p : Char × Nat := ⟨'\"', 0⟩\n"
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_after_interp_char": (
                False,
                "def s : String := s!\"{'\"'}\"\n"
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_after_escaped_squote": (
                False,
                "def cs : List Char := ['\\'', '\"']\n"
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "warn_sorry_after_dbg_trace": (
                False,
                "def f : Nat := dbg_trace \"{'\"'}\"; 0\n"
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "skip_kernel_tc_after_escaped_squote": (
                False,
                "def cs : List Char := ['\\'', '\"']\n"
                "set_option debug.skipKernelTC true in theorem bad : 1 = 1 := by decide +kernel\n",
            ),
            "guard_msgs_drop_warning": (
                False,
                "#guard_msgs (drop warning) in example : False := by admit\n"
                "theorem ok : True := trivial\n",
            ),
            "skip_kernel_tc": (
                False,
                "set_option debug.skipKernelTC true in theorem bad : 1 = 1 := by decide +kernel\n",
            ),
            "open_in": (False, "open Nat in theorem bad : False := sorry\n"),
            "char_dquote": (False, "def q : Char := '\"'\ntheorem bad : False := sorry\n"),
            "char_dquote_warn_sorry": (
                False,
                "def q : Char := '\"'\nset_option warn.sorry false in example : False := by admit\n",
            ),
            "instance_sorry": (False, "instance : Nonempty False := sorry\n"),
            "def_sorry": (False, "def proof : False := sorry\n"),
            "axiom_cheat": (False, "axiom bad : False\n"),
            "example_sorry": (False, "example : False := sorry\n"),
            "example_admit": (False, "example : False := by admit\ntheorem ok : True := trivial\n"),
            "private_sorry": (False, "private theorem hidden : False := sorry\ntheorem ok : True := trivial\n"),
            "macro_sorry": (False, 'macro "mk" : command => `(theorem hidden : False := sorry)\nmk\n'),
            "mutual_inductive_scc_axiom": (
                False,
                "axiom badAx : Type\n"
                "mutual\n"
                "  inductive CycA : Type\n"
                "    | mk : CycB → CycA\n"
                "  inductive CycB : Type\n"
                "    | mk : CycA → badAx → CycB\n"
                "end\n"
                "theorem ok : True := trivial\n",
            ),
            "exit_spoof": (False, "theorem foo : False := sorry\n#exit\n"),
            "native_decide": (False, "theorem nd : 1 + 1 = 2 := by native_decide\n"),
            "broad_import": (False, "import Mathlib\ntheorem ok : True := trivial\n"),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for name, (expected, src) in cases.items():
                lean_file = root / f"{name}.lean"
                lean_file.write_text(src, encoding="utf-8")
                res = verifier.verify_file(lean_file, standalone=True, allow_no_theorems=True)
                self.assertEqual(
                    res.passed,
                    expected,
                    f"case {name!r}: expected passed={expected}, got errors={res.errors}, bad={res.disallowed_axioms}",
                )
                if name in (
                    "warn_sorry_guillemet",
                    "warn_sorry_after_raw_backslash",
                    "warn_sorry_after_raw_hash",
                    "warn_sorry_after_anon_ctor_char",
                    "warn_sorry_after_interp_char",
                    "warn_sorry_after_escaped_squote",
                    "warn_sorry_after_dbg_trace",
                    "warn_sorry_even_in_comment_rejected",
                ):
                    self.assertIn(
                        "warn.sorry",
                        res.stderr,
                        f"case {name!r}: expected warn.sorry directive rejection, got stderr={res.stderr!r}",
                    )
                if name == "guard_msgs_drop_warning":
                    self.assertIn("guard_msgs", res.stderr)
                if name in ("skip_kernel_tc", "skip_kernel_tc_after_escaped_squote"):
                    self.assertIn("debug.skipKernelTC", res.stderr)
                if name == "mutual_inductive_scc_axiom":
                    for decl in ("CycA", "CycA.mk", "CycB", "CycB.mk"):
                        self.assertIn(
                            "badAx",
                            res.disallowed_axioms.get(decl, []),
                            f"Tarjan SCC must report badAx for {decl}, got {res.disallowed_axioms}",
                        )

            # Explicit --theorem must reject non-theorem defs (e.g., an unproved open Prop).
            open_prop = root / "open_prop.lean"
            open_prop.write_text("def OpenProp : Prop := False\n", encoding="utf-8")
            res_def = verifier.verify_file(
                open_prop, theorems=["OpenProp"], standalone=True
            )
            self.assertFalse(res_def.passed)
            self.assertEqual(res_def.missing_axiom_reports, ("OpenProp",))

    @unittest.skipUnless(shutil.which("lake") is not None, "real Lake binary not installed")
    def test_real_lean_compiled_mode_parity_bypasses_and_fallbacks(self) -> None:
        modules: dict[str, tuple[bool, str]] = {
            "Clean": (
                True,
                "namespace Clean\n"
                "/-- A proof by `sorry` settles nothing. -/\n"
                'def rawClean : String := r"\\"\n'
                "def anonClean : Char × Nat := ⟨'\"', 0⟩\n"
                "def escapedQuoteClean : List Char := ['\\'', '\"']\n"
                "def interpClean : String := s!\"{'\"'}\"\n"
                "@[simp] theorem αResult : True := trivial\n"
                "theorem add_one_comm (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n"
                "end Clean\n",
            ),
            "InfoEvalClean": (
                True,
                "namespace InfoEvalClean\n"
                '#eval IO.println "declaration uses \'sorry\'"\n'
                "theorem ok : True := trivial\n"
                "end InfoEvalClean\n",
            ),
            "SorryThm": (False, "namespace SorryThm\ntheorem bad : False := sorry\nend SorryThm\n"),
            "ExampleAdmit": (
                False,
                "namespace ExampleAdmit\nexample : False := by admit\ntheorem ok : True := trivial\nend ExampleAdmit\n",
            ),
            "WarnSorryBypass": (
                False,
                "namespace WarnSorryBypass\n"
                'def s : String := r"\\"\n'
                "def p : Char × Nat := ⟨'\"', 0⟩\n"
                "def cs : List Char := ['\\'', '\"']\n"
                "def d : Nat := dbg_trace \"{'\"'}\"; 0\n"
                "def q : String := s!\"{'\"'}\"\n"
                "set_option warn.sorry false in example : False := by admit\n"
                "theorem ok : True := trivial\n"
                "end WarnSorryBypass\n",
            ),
            "GuardMsgsBypass": (
                False,
                "namespace GuardMsgsBypass\n"
                "#guard_msgs (drop warning) in example : False := by admit\n"
                "theorem ok : True := trivial\n"
                "end GuardMsgsBypass\n",
            ),
            "SkipKernelTC": (
                False,
                "namespace SkipKernelTC\n"
                "set_option debug.skipKernelTC true in theorem bad : 1 = 1 := by decide +kernel\n"
                "end SkipKernelTC\n",
            ),
            "PrivateSorry": (
                False,
                "namespace PrivateSorry\nprivate theorem hidden : False := sorry\ntheorem ok : True := trivial\nend PrivateSorry\n",
            ),
            "DefSorry": (
                False,
                "namespace DefSorry\ndef badDef : False := sorry\ntheorem ok : True := trivial\nend DefSorry\n",
            ),
            "InstanceSorry": (
                False,
                "namespace InstanceSorry\ninstance : Nonempty False := sorry\ntheorem ok : True := trivial\nend InstanceSorry\n",
            ),
            "CustomAxiom": (
                False,
                "namespace CustomAxiom\naxiom badAx : False\ntheorem ok : True := trivial\nend CustomAxiom\n",
            ),
            "NativeDecide": (
                False,
                "namespace NativeDecide\ntheorem nd : 1 + 1 = 2 := by native_decide\nend NativeDecide\n",
            ),
            "MacroSorry": (
                False,
                'namespace MacroSorry\nmacro "mk" : command => `(theorem hidden : False := sorry)\n'
                "mk\ntheorem ok : True := trivial\nend MacroSorry\n",
            ),
            "MutualInductiveSCC": (
                False,
                "namespace MutualInductiveSCC\n"
                "axiom badAx : Type\n"
                "mutual\n"
                "  inductive CycA : Type\n"
                "    | mk : CycB → CycA\n"
                "  inductive CycB : Type\n"
                "    | mk : CycA → badAx → CycB\n"
                "end\n"
                "theorem ok : True := trivial\n"
                "end MutualInductiveSCC\n",
            ),
            "ModulePrivateNativeDecide": (
                False,
                "module\n"
                "namespace ModulePrivateNativeDecide\n"
                "private theorem modNd : 1 + 1 = 2 := by native_decide\n"
                "public theorem modOk : True := trivial\n"
                "end ModulePrivateNativeDecide\n",
            ),
            "ModulePrivateAxiom": (
                False,
                "module\n"
                "namespace ModulePrivateAxiom\n"
                "private axiom modAx : False\n"
                "public theorem modOk : True := trivial\n"
                "end ModulePrivateAxiom\n",
            ),
            "BroadImport": (
                False,
                "import Mathlib\nnamespace BroadImport\ntheorem ok : True := trivial\nend BroadImport\n",
            ),
            "OpenPropOnly": (
                True,
                "def OpenProp : Prop := False\n",
            ),
        }

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "lakefile.toml").write_text(
                textwrap.dedent(
                    """\
                    name = "demo"
                    defaultTargets = ["Demo"]

                    [[lean_lib]]
                    name = "Mathlib"

                    [[lean_lib]]
                    name = "Demo"
                    """
                ),
                encoding="utf-8",
            )
            (root / "Mathlib.lean").write_text("theorem stub : True := trivial\n", encoding="utf-8")
            demo_dir = root / "Demo"
            demo_dir.mkdir()

            for name, (_, src) in modules.items():
                (demo_dir / f"{name}.lean").write_text(src, encoding="utf-8")

            # Extra modules for stale-edit, synthetic-trace, collision, and unbuilt-fallback tests.
            stale_file = demo_dir / "StaleEdit.lean"
            stale_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            synth_file = demo_dir / "SynthTrace.lean"
            synth_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            collide_a = demo_dir / "CollideA.lean"
            collide_a.write_text("theorem sharedRoot : True := trivial\n", encoding="utf-8")
            collide_b = demo_dir / "CollideB.lean"
            collide_b.write_text("theorem sharedRoot : True := trivial\n", encoding="utf-8")

            (root / "Demo.lean").write_text(
                "import Demo.Clean\n", encoding="utf-8"
            )

            build_targets = [
                "Mathlib",
                "Demo",
                *(f"Demo.{name}" for name in modules),
                "Demo.StaleEdit",
                "Demo.SynthTrace",
                "Demo.CollideA",
                "Demo.CollideB",
            ]
            proc = subprocess.run(
                ["lake", "build", *build_targets],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}")

            # 1. Verify all built positive and negative modules in one compiled batch.
            batch_files = [demo_dir / f"{name}.lean" for name in modules]
            compiled_results = verifier.verify_files(
                batch_files,
                compiled=True,
                allow_no_theorems=True,
                timeout_seconds=120,
            )
            self.assertEqual(len(compiled_results), len(modules))
            by_name = {
                name: res for name, res in zip(modules.keys(), compiled_results, strict=True)
            }
            for name, (expected, _) in modules.items():
                res = by_name[name]
                self.assertEqual(
                    res.mode,
                    "lake-compiled",
                    f"case {name!r}: expected lake-compiled mode, got {res.mode} (errors={res.errors})",
                )
                self.assertEqual(
                    res.passed,
                    expected,
                    f"case {name!r}: expected passed={expected}, got errors={res.errors}, bad={res.disallowed_axioms}",
                )

            for decl in (
                "MutualInductiveSCC.CycA",
                "MutualInductiveSCC.CycA.mk",
                "MutualInductiveSCC.CycB",
                "MutualInductiveSCC.CycB.mk",
            ):
                self.assertIn(
                    "MutualInductiveSCC.badAx",
                    by_name["MutualInductiveSCC"].disallowed_axioms.get(decl, []),
                    f"Tarjan SCC must report badAx for {decl}, got {by_name['MutualInductiveSCC'].disallowed_axioms}",
                )
            self.assertIn("CustomAxiom.badAx", by_name["CustomAxiom"].disallowed_axioms.get("CustomAxiom.badAx", []))
            self.assertTrue(
                any(
                    ax in ("Lean.ofReduceBool", "Lean.trustCompiler") or "native_decide" in ax
                    for ax in by_name["NativeDecide"].disallowed_axioms.get("NativeDecide.nd", [])
                ),
                f"expected compiler axiom in {by_name['NativeDecide'].disallowed_axioms}",
            )
            # Warning-free Lean 4.33 `module` files MUST still have their private declarations audited.
            self.assertTrue(
                by_name["ModulePrivateNativeDecide"].disallowed_axioms,
                f"expected disallowed private native_decide axiom in {by_name['ModulePrivateNativeDecide']}",
            )
            self.assertTrue(
                by_name["ModulePrivateAxiom"].disallowed_axioms,
                f"expected disallowed private axiom in {by_name['ModulePrivateAxiom']}",
            )
            self.assertIn("warn.sorry", by_name["WarnSorryBypass"].stderr)
            self.assertIn("guard_msgs", by_name["GuardMsgsBypass"].stderr)
            self.assertIn("debug.skipKernelTC", by_name["SkipKernelTC"].stderr)
            self.assertEqual(by_name["BroadImport"].broad_imports, ("Mathlib",))

            # 2. Check exact theorem and axiom parity between compiled and source modes on Clean.
            src_clean = verifier.verify_file(demo_dir / "Clean.lean", allow_no_theorems=True)
            self.assertTrue(src_clean.passed)
            self.assertEqual(by_name["Clean"].theorems, src_clean.theorems)
            self.assertEqual(by_name["Clean"].axioms, src_clean.axioms)
            self.assertEqual(by_name["Clean"].disallowed_axioms, src_clean.disallowed_axioms)

            # 3. Explicit --theorem rejects non-theorem defs in compiled mode too.
            open_prop_res = verifier.verify_files(
                [demo_dir / "OpenPropOnly.lean"],
                theorems=["OpenProp"],
                compiled=True,
                timeout_seconds=120,
            )[0]
            self.assertEqual(open_prop_res.mode, "lake-compiled")
            self.assertFalse(open_prop_res.passed)
            self.assertEqual(open_prop_res.missing_axiom_reports, ("OpenProp",))

            # 4. Two mutually un-imported built modules with colliding root declarations both pass.
            collide_res = verifier.verify_files(
                [collide_a, collide_b], compiled=True, timeout_seconds=120
            )
            self.assertTrue(all(r.passed and r.mode == "lake-compiled" for r in collide_res))

            # 5. Stale .olean (edited after build) MUST fall back to source mode and catch sorry.
            stale_file.write_text("theorem ok : False := sorry\n", encoding="utf-8")

            # 6. Un-imported / unbuilt tracked .lean file MUST fall back to source mode (never skip).
            unbuilt_bad = demo_dir / "UnbuiltBad.lean"
            unbuilt_bad.write_text("theorem sneaky : False := sorry\n", encoding="utf-8")

            # 7. Synthetic .trace MUST fall back to source mode.
            synth_trace = root / ".lake" / "build" / "lib" / "lean" / "Demo" / "SynthTrace.trace"
            trace_data = json.loads(synth_trace.read_text(encoding="utf-8"))
            trace_data["synthetic"] = True
            synth_trace.write_text(json.dumps(trace_data), encoding="utf-8")

            mixed = verifier.verify_files(
                [demo_dir / "Clean.lean", stale_file, unbuilt_bad, synth_file],
                compiled=True,
                jobs=2,
                timeout_seconds=120,
            )
            self.assertEqual([r.mode for r in mixed], ["lake-compiled", "lake", "lake", "lake"])
            self.assertTrue(mixed[0].passed)
            self.assertFalse(mixed[1].passed)
            self.assertIn("sorryAx", mixed[1].disallowed_axioms.get("ok", []))
            self.assertFalse(mixed[2].passed)
            self.assertIn("sorryAx", mixed[2].disallowed_axioms.get("sneaky", []))
            self.assertTrue(mixed[3].passed)


class IndexFormalConjecturesTests(unittest.TestCase):
    def test_parses_multiline_attributes_examples_instances_filters_and_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            erdos = root / "FormalConjectures" / "ErdosProblems" / "sample.lean"
            erdos.parent.mkdir(parents=True)
            erdos.write_text(
                textwrap.dedent(
                    """\
                    module
                    public import FormalConjecturesUtil
                    @[expose] public section
                    namespace Arxiv.«2211.10788»

                    /--
                    @[category research open, AMS 99]
                    theorem inside_docstring : True := sorry
                    -/
                    @[category test, AMS 5]
                    example : 1 + 1 = 2 := rfl

                    theorem untagged_after_example : True := trivial

                    @[category research open, question, AMS 11 5]
                    theorem conjecture.part_a : True := by
                      sorry

                    @[category research solved,
                      AMS 5,
                      formal_proof using lean4 at "https://example.invalid/proof"]
                    theorem already_settled : True := by
                      trivial

                    theorem unrelated_untagged : True := by
                      sorry

                    @[category research open, AMS 11]
                    instance : Nonempty Nat := ⟨0⟩

                    theorem untagged_after_instance : True := trivial

                    @[category research open, AMS 11]
                    theorem inline_open : True := by sorry

                    end Arxiv.«2211.10788»
                    """
                ),
                encoding="utf-8",
            )
            oeis = root / "FormalConjectures" / "OEIS" / "100.lean"
            oeis.parent.mkdir(parents=True)
            oeis.write_text(
                "@[category research open, AMS 11] theorem z_inline : True := by sorry\n",
                encoding="utf-8",
            )

            open_records = indexer.index_repository(root, category="research open")
            self.assertEqual(
                [r.declaration for r in open_records],
                [
                    "Arxiv.«2211.10788».conjecture.part_a",
                    "Arxiv.«2211.10788».<instance:L29>",
                    "Arxiv.«2211.10788».inline_open",
                    "z_inline",
                ],
            )
            self.assertEqual(open_records[0].source, "ErdosProblems")
            self.assertTrue(open_records[0].is_question)
            self.assertEqual(open_records[0].ams, (11, 5))
            self.assertTrue(open_records[0].has_sorry)
            self.assertFalse(open_records[1].has_sorry)

            questions_only = indexer.index_repository(root, category="research open", questions_only=True)
            self.assertEqual([r.declaration for r in questions_only], ["Arxiv.«2211.10788».conjecture.part_a"])

            oeis_only = indexer.index_repository(root, category="research open", source="OEIS")
            self.assertEqual([r.declaration for r in oeis_only], ["z_inline"])

            all_records = indexer.index_repository(root, category="all")
            self.assertEqual(len(all_records), 6)
            self.assertNotIn("Arxiv.«2211.10788».untagged_after_example", [r.declaration for r in all_records])
            self.assertNotIn("Arxiv.«2211.10788».untagged_after_instance", [r.declaration for r in all_records])
            settled = [r for r in all_records if r.declaration == "Arxiv.«2211.10788».already_settled"][0]
            self.assertFalse(settled.has_sorry)
            self.assertEqual(settled.formal_proof, "https://example.invalid/proof")
            self.assertIsNone(open_records[0].formal_proof)
            self.assertEqual(all_records, sorted(all_records, key=lambda r: (r.path, r.line)))

            ams11 = indexer.index_repository(root, category="all", ams_code=11)
            self.assertEqual(len(ams11), 4)

            summary = indexer.summarize(all_records)
            self.assertEqual(summary["statements"], 6)
            self.assertEqual(summary["files"], 2)

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = indexer.main(["--root", str(root), "--questions-only"])
            self.assertEqual(rc, 0)
            lines = [json.loads(line) for line in buf.getvalue().splitlines() if line.strip()]
            self.assertEqual([item["declaration"] for item in lines], ["Arxiv.«2211.10788».conjecture.part_a"])

    def test_records_upstream_repo_and_commit_provenance_from_git_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            target = root / "FormalConjectures" / "OEIS" / "251758.lean"
            target.parent.mkdir(parents=True)
            target.write_text(
                "namespace OeisA251758\n"
                "@[category research open, question, AMS 11]\n"
                "theorem firstCommitClaim : True := by sorry\n"
                "end OeisA251758\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
            subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.invalid"], check=True)
            subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(root),
                    "remote",
                    "add",
                    "origin",
                    "https://token-user:secret-pass@github.com/google-deepmind/formal-conjectures.git",
                ],
                check=True,
            )
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "first"], check=True)
            first_sha = subprocess.check_output(
                ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
            ).strip()

            target.write_text(
                "namespace OeisA251758\n"
                "@[category research open, question, AMS 11]\n"
                "theorem conjecture : True := by sorry\n"
                "end OeisA251758\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "second"], check=True)
            head_sha = subprocess.check_output(
                ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
            ).strip()

            records = indexer.index_repository(root)
            self.assertEqual([r.declaration for r in records], ["OeisA251758.conjecture"])
            self.assertEqual(
                records[0].source_repo,
                "https://github.com/google-deepmind/formal-conjectures.git",
            )
            self.assertEqual(records[0].source_commit, head_sha)

            # Specifying an earlier commit reads that exact commit's tree and sanitizes --source-repo.
            from_first = indexer.index_repository(
                root,
                source_repo="https://user:pw@example.invalid/custom.git",
                source_commit=first_sha,
            )
            self.assertEqual([r.declaration for r in from_first], ["OeisA251758.firstCommitClaim"])
            self.assertEqual(from_first[0].source_repo, "https://example.invalid/custom.git")
            self.assertEqual(from_first[0].source_commit, first_sha)

            # Mutating the working tree without committing never attributes localClaim to HEAD.
            target.write_text(
                "namespace OeisA251758\n"
                "@[category research open, question, AMS 11]\n"
                "theorem localClaim : True := by sorry\n"
                "end OeisA251758\n",
                encoding="utf-8",
            )
            from_head = indexer.index_repository(root)
            self.assertEqual([r.declaration for r in from_head], ["OeisA251758.conjecture"])
            self.assertEqual(from_head[0].source_commit, head_sha)

            from_worktree = indexer.index_repository(root, working_tree=True)
            self.assertEqual([r.declaration for r in from_worktree], ["OeisA251758.localClaim"])
            self.assertIsNone(from_worktree[0].source_commit)

    def test_matches_upstream_github_prs_and_issues_without_prefix_collisions(self) -> None:
        self.assertEqual(
            indexer._parse_github_owner_repo("https://github.com/google-deepmind/formal-conjectures.git"),
            ("google-deepmind", "formal-conjectures"),
        )
        self.assertEqual(
            indexer._parse_github_owner_repo("git@github.com:google-deepmind/formal-conjectures.git"),
            ("google-deepmind", "formal-conjectures"),
        )
        self.assertEqual(
            indexer._parse_github_owner_repo("google-deepmind/formal-conjectures"),
            ("google-deepmind", "formal-conjectures"),
        )
        self.assertIsNone(indexer._parse_github_owner_repo("https://example.invalid/a/b.git"))

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            files = {
                "FormalConjectures/OEIS/251758.lean": (
                    "namespace OeisA251758\n"
                    "@[category research open, question, AMS 11]\n"
                    "theorem conjecture : True := by sorry\n"
                    "end OeisA251758\n"
                ),
                "FormalConjectures/OEIS/25.lean": (
                    "namespace OeisA25\n"
                    "@[category research open, question, AMS 11]\n"
                    "theorem conjecture : True := by sorry\n"
                    "end OeisA25\n"
                ),
                "FormalConjectures/OEIS/224.lean": (
                    "namespace OeisA224\n"
                    "@[category research open, AMS 11]\n"
                    "theorem conjecture : True := by sorry\n"
                    "end OeisA224\n"
                ),
                "FormalConjectures/ErdosProblems/602.lean": (
                    "namespace Erdos602\n"
                    "@[category research open, AMS 5]\n"
                    "theorem conjecture : True := by sorry\n"
                    "end Erdos602\n"
                ),
                "FormalConjectures/ErdosProblems/60.lean": (
                    "namespace Erdos60\n"
                    "@[category research open, AMS 5]\n"
                    "theorem conjecture : True := by sorry\n"
                    "end Erdos60\n"
                ),
            }
            for rel, content in files.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(content, encoding="utf-8")

            activity_path = root / "activity.json"
            activity_items = [
                indexer.UpstreamActivityItem(
                    number=8297,
                    kind="pr",
                    state="open",
                    title="feat(OEIS/251758): link Lean 4 formal proof of OeisA251758.conjecture",
                    url="https://github.com/google-deepmind/formal-conjectures/pull/8297",
                    files=("FormalConjectures/OEIS/251758.lean",),
                    head_ref="feat/oeis-251758",
                ),
                indexer.UpstreamActivityItem(
                    number=8766,
                    kind="issue",
                    state="open",
                    title="OEIS A000224 (Ordowski): partial search",
                    url="https://github.com/google-deepmind/formal-conjectures/issues/8766",
                ),
                indexer.UpstreamActivityItem(
                    number=9001,
                    kind="issue",
                    state="open",
                    title="Discussion of Erdős Problem #602",
                    url="https://github.com/google-deepmind/formal-conjectures/issues/9001",
                ),
            ]
            indexer.save_github_activity(activity_path, activity_items, repo="google-deepmind/formal-conjectures")

            # Without activity flags, upstream fields remain None (unchecked).
            unchecked = indexer.index_repository(root)
            self.assertTrue(all(r.upstream_prs is None and r.upstream_issues is None for r in unchecked))

            # CLI with --github-activity-json attaches exact matches without prefix collisions.
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = indexer.main(["--root", str(root), "--github-activity-json", str(activity_path)])
            self.assertEqual(rc, 0)
            by_path = {
                row["path"]: row
                for row in (json.loads(line) for line in buf.getvalue().splitlines() if line.strip())
            }
            self.assertEqual([m["number"] for m in by_path["FormalConjectures/OEIS/251758.lean"]["upstream_prs"]], [8297])
            self.assertIn("file_path", by_path["FormalConjectures/OEIS/251758.lean"]["upstream_prs"][0]["matched_by"])
            self.assertEqual(by_path["FormalConjectures/OEIS/25.lean"]["upstream_prs"], [])
            self.assertEqual(by_path["FormalConjectures/OEIS/25.lean"]["upstream_issues"], [])
            self.assertEqual([m["number"] for m in by_path["FormalConjectures/OEIS/224.lean"]["upstream_issues"]], [8766])
            self.assertEqual([m["number"] for m in by_path["FormalConjectures/ErdosProblems/602.lean"]["upstream_issues"]], [9001])
            self.assertEqual(by_path["FormalConjectures/ErdosProblems/60.lean"]["upstream_issues"], [])

            # --only-untouched keeps only records with zero matched PRs and issues.
            buf_untouched = io.StringIO()
            with contextlib.redirect_stdout(buf_untouched):
                rc_u = indexer.main([
                    "--root", str(root),
                    "--github-activity-json", str(activity_path),
                    "--only-untouched",
                ])
            self.assertEqual(rc_u, 0)
            untouched_paths = [
                json.loads(line)["path"]
                for line in buf_untouched.getvalue().splitlines()
                if line.strip()
            ]
            self.assertEqual(
                untouched_paths,
                ["FormalConjectures/ErdosProblems/60.lean", "FormalConjectures/OEIS/25.lean"],
            )

            # --summary includes upstream activity counts when checked.
            buf_sum = io.StringIO()
            with contextlib.redirect_stdout(buf_sum):
                rc_s = indexer.main([
                    "--root", str(root),
                    "--github-activity-json", str(activity_path),
                    "--summary",
                ])
            self.assertEqual(rc_s, 0)
            summary = json.loads(buf_sum.getvalue())
            self.assertEqual(summary["with_upstream_pr"], 1)
            self.assertEqual(summary["with_upstream_issue"], 2)
            self.assertEqual(summary["with_upstream_activity"], 3)
            self.assertEqual(summary["untouched_upstream"], 2)

            # --only-untouched without activity input returns exit code 2.
            err_buf = io.StringIO()
            with contextlib.redirect_stderr(err_buf):
                rc_bad = indexer.main(["--root", str(root), "--only-untouched"])
            self.assertEqual(rc_bad, 2)


class CheckPriorArtTests(unittest.TestCase):
    def test_finds_repositories_from_the_frontier_map_missed_cases(self) -> None:
        # Cases from frontier/missed-cases.csv. The terms matched GitHub's public
        # repository search, including README matches in the generically named math repo.
        matches = {
            "Extended Riemann Hypothesis": ("AxiomMath/erh-totally-real", "2026-11-29"),
            "riemann-hypothesis": ("leanprover-community/riemann-hypothesis", "2026-11-20"),
            "quadratic Boolean maps": ("my-name-is-yu/math", "2026-11-28"),
        }

        def fixture_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            request = urlsplit(url)
            if request.path != "/search/repositories":
                return prior_art.HttpResponse(200, '{"items": [], "entries": []}')

            query = parse_qs(request.query)["q"][0]
            _, term, qualifiers = query.split('"')
            self.assertIn("in:name,description,readme", qualifiers.split())
            self.assertIn("is:public", qualifiers.split())
            name, date = matches[term]
            items = [
                {
                    "full_name": name,
                    "html_url": f"https://github.com/{name}",
                    "created_at": f"{date}T00:00:00Z",
                },
                {
                    "full_name": "Own-Org/Own-Repo",
                    "html_url": "https://github.com/Own-Org/Own-Repo",
                },
            ]
            return prior_art.HttpResponse(200, json.dumps({"items": items}))

        report = prior_art.run_prior_art_check(
            queries=list(matches),
            excluded_repos=["own-org/own-repo"],
            token="",
            include_arxiv=False,
            transport=fixture_transport,
        )
        by_venue = {venue.venue: venue for venue in report.venues}
        self.assertEqual(report.status, "hits_found")
        self.assertEqual(by_venue["github_issues"].hits, ())
        repositories = by_venue["github_repositories"]
        self.assertEqual(repositories.status, "ok")
        self.assertEqual(
            [(hit.title, hit.url, hit.date) for hit in repositories.hits],
            [(name, f"https://github.com/{name}", date) for name, date in matches.values()],
        )
        self.assertIn("https://github.com/AxiomMath/erh-totally-real", prior_art.format_markdown(report))

    def test_reports_partial_repository_results_and_keeps_matches(self) -> None:
        def fixture_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if urlsplit(url).path != "/search/repositories":
                return prior_art.HttpResponse(200, '{"items": [], "entries": []}')
            return prior_art.HttpResponse(200, json.dumps({
                "incomplete_results": True,
                "items": [{"full_name": "example/proof", "html_url": "https://github.com/example/proof"}],
            }))

        report = prior_art.run_prior_art_check(
            queries=["proof"], token="fake-token", include_arxiv=False, transport=fixture_transport,
        )
        repositories = next(venue for venue in report.venues if venue.venue == "github_repositories")
        self.assertEqual(repositories.status, "error")
        self.assertEqual([hit.url for hit in repositories.hits], ["https://github.com/example/proof"])

    def test_read_timeout_leaves_a_report_with_other_venues(self) -> None:
        def open_request(request, *, timeout):
            response = mock.MagicMock()
            response.__enter__.return_value = response
            response.status = 200
            response.read.return_value = b'{"items": []}'
            if "data.palomar-registry.org" in request.full_url:
                response.read.side_effect = TimeoutError("read timed out")
            elif "export.arxiv.org" in request.full_url:
                response.read.return_value = b'<feed xmlns="http://www.w3.org/2005/Atom"/>'
            return response

        with mock.patch.object(prior_art, "urlopen", side_effect=open_request):
            report = prior_art.run_prior_art_check(
                queries=["test term"], token="fake-token", use_cache=False
            )
        venues = {venue.venue: venue for venue in report.venues}
        self.assertEqual(report.status, "incomplete")
        self.assertEqual(venues["palomar"].status, "error")
        self.assertEqual(venues["github_code"].status, "ok")
        self.assertEqual(venues["arxiv"].status, "ok")

    def test_aggregates_hits_filters_excluded_repos_and_formats_markdown(self) -> None:
        def fake_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/repos/google-deepmind/formal-conjectures/issues/8297/comments" in url:
                return prior_art.HttpResponse(200, "[]")
            if "/search/issues?" in url and "repo%3Agoogle-deepmind%2Fformal-conjectures" in url:
                query = parse_qs(urlsplit(url).query)["q"][0]
                if query != 'repo:google-deepmind/formal-conjectures "OeisA251758.conjecture" is:public':
                    return prior_art.HttpResponse(200, '{"items": []}')
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 8297,
                                    "state": "open",
                                    "title": "feat(OEIS/251758): link Lean 4 formal proof",
                                    "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/8297",
                                    "pull_request": {},
                                    "comments": 2,
                                    "created_at": "2026-11-25T17:33:10Z",
                                }
                            ]
                        }
                    ),
                )
            if "/search/issues?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 12805,
                                    "state": "open",
                                    "title": "A251758 discussion",
                                    "html_url": "https://github.com/the-omega-institute/trureturing/issues/12805",
                                    "comments": 4,
                                    "created_at": "2026-10-04T00:00:00Z",
                                },
                                {
                                    "number": 1,
                                    "state": "open",
                                    "title": "Self repo issue should be excluded",
                                    "html_url": "https://github.com/self-org/self-repo/issues/1",
                                    "comments": 0,
                                    "created_at": "2026-11-30T00:00:00Z",
                                },
                            ]
                        }
                    ),
                )
            if "/search/code?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "total_count": 2,
                            "items": [
                                {
                                    "path": "Proof.lean",
                                    "html_url": "https://github.com/pablodrake/oeis-a251758/blob/main/Proof.lean",
                                    "repository": {"full_name": "pablodrake/oeis-a251758"},
                                },
                                {
                                    "path": "Own.lean",
                                    "html_url": "https://github.com/self-org/self-repo/blob/main/Own.lean",
                                    "repository": {"full_name": "self-org/self-repo"},
                                },
                            ],
                        }
                    ),
                )
            if "/search/repositories?" in url:
                return prior_art.HttpResponse(200, '{"items": []}')
            if "palomar-registry.org" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "entries": [
                                {
                                    "id": "PALOMAR-2026-11-30-000001",
                                    "title": "Sample Palomar hit",
                                    "published_at": "2026-11-30T01:00:00Z",
                                    "source": {"repository": "ext/repo"},
                                    "formalization": {"theorem_names": ["Sample.thm"]},
                                }
                            ]
                        }
                    ),
                )
            if "lefttosolve.com/api/solved-elsewhere" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "count": 1,
                            "reports": {
                                "oeis-251758-extra": {
                                    "at": "2026-11-27T12:00:00Z",
                                    "url": "https://example.invalid/a251758",
                                }
                            },
                        }
                    ),
                )
            if "lefttosolve.com/api/problems/OeisA251758.conjecture" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "id": "OeisA251758.conjecture",
                            "title": "OEIS A251758",
                            "source": "formal-conjectures",
                            "solved": True,
                            "pending": False,
                            "claimed": False,
                            "liveAgents": 0,
                            "excerpt": "Settled at 35336848261.",
                        }
                    ),
                )
            if "lefttosolve.com/api/problems?" in url:
                return prior_art.HttpResponse(200, json.dumps({"items": []}))
            if "/repos/teorth/erdosproblems/contents/data/problems.yaml" in url:
                return prior_art.HttpResponse(
                    200,
                    '- number: "999"\n'
                    "  status:\n"
                    '    state: "disproved"\n'
                    '    last_update: "2026-11-26"\n'
                    '  oeis: ["A251758"]\n',
                )
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(
                    200,
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<feed xmlns="http://www.w3.org/2005/Atom">'
                    "<entry>"
                    "<id>http://arxiv.org/abs/2611.00001v1</id>"
                    "<title>Adjacent Divisors Paper</title>"
                    "<published>2026-11-01T00:00:00Z</published>"
                    "<author><name>A. Author</name></author>"
                    "</entry></feed>",
                )
            if "api.openalex.org" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "results": [
                                {
                                    "id": "https://openalex.org/W12345",
                                    "doi": "https://doi.org/10.1234/example",
                                    "display_name": "Published Journal Paper",
                                    "publication_date": "2005-06-01",
                                    "authorships": [{"author": {"display_name": "M. Author"}}],
                                    "primary_location": {"source": {"display_name": "Journal of Algebra"}},
                                }
                            ]
                        }
                    ),
                )
            if "hexagonmath.org" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "works": [
                                {
                                    "identifier": "hex.2611.00042",
                                    "title": "Hexagon Preprint on A251758",
                                    "publishedAt": "2026-11-29 10:15:00",
                                    "authors": [{"name": "H. Author"}],
                                    "subject": "math.NT",
                                    "links": {"record": "https://hexagonmath.org/abs/hex.2611.00042"},
                                }
                            ]
                        }
                    ),
                )
            if "zenodo.org/api/records" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "hits": {
                                "hits": [
                                    {
                                        "id": 9001,
                                        "conceptrecid": "9000",
                                        "doi": "10.5281/zenodo.9001",
                                        "doi_url": "https://doi.org/10.5281/zenodo.9001",
                                        "metadata": {
                                            "title": "Self Zenodo Snapshot",
                                            "publication_date": "2026-11-30",
                                            "creators": [{"name": "Self Author"}],
                                            "related_identifiers": [
                                                {
                                                    "identifier": "https://github.com/self-org/self-repo/tree/v1",
                                                    "relation": "isSupplementTo",
                                                }
                                            ],
                                        },
                                    },
                                    {
                                        "id": 9002,
                                        "conceptrecid": "9002",
                                        "doi": "10.5281/zenodo.9002",
                                        "doi_url": "https://doi.org/10.5281/zenodo.9002",
                                        "metadata": {
                                            "title": "External Zenodo Record",
                                            "publication_date": "2026-11-28",
                                            "creators": [{"name": "Z. Author"}],
                                        },
                                    },
                                ]
                            }
                        }
                    ),
                )
            if "isitsolved.com/api/search" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "results": [
                                {
                                    "kind": "outclaim",
                                    "id": "IIS-C-2517",
                                    "title": "OEIS A251758 Conjecture: disproved",
                                    "snippet": "Counterexample at **35336848261** verified in Lean 4.",
                                    "url": "https://isitsolved.com/claims/2517",
                                }
                            ]
                        }
                    ),
                )
            if "qiqc-op.com/api/index.json" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "problems": [
                                {
                                    "id": "Q-251758",
                                    "title": "Quantum analog of A251758",
                                    "status": "Solved",
                                    "url": "https://qiqc-op.com/problem/Q-251758/",
                                    "updated": "2026-11-28",
                                },
                                {
                                    "id": "Q-OPEN",
                                    "title": "Unsolved A251758 variant",
                                    "status": "Unsolved",
                                    "url": "https://qiqc-op.com/problem/Q-OPEN/",
                                },
                            ]
                        }
                    ),
                )
            if "airr.science/assets/search-index.json" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        [
                            {
                                "id": "ARR-2026-A251758TEST",
                                "title": "Bounds for OEIS A251758",
                                "abstract": "Disproves A251758 via counterexample 35336848261.",
                                "keywords": ["A251758", "Lean 4"],
                                "subjects": ["Mathematics", "Number Theory"],
                                "status": "accepted",
                                "date": "2026-11-29",
                                "url": "/papers/ARR-2026-A251758TEST/",
                            },
                            {
                                "id": "ARR-2026-WITHDRAWN01",
                                "title": "Withdrawn A251758 draft",
                                "status": "withdrawn",
                                "url": "/papers/ARR-2026-WITHDRAWN01/",
                            },
                        ]
                    ),
                )
            if "/repos/kolinhuang0427/open-math-results/contents/README.md" in url:
                return prior_art.HttpResponse(
                    200,
                    "| # | Target | Conjecture |\n"
                    "|---|---|---|\n"
                    "| 1 | [`oeis-A251758`](targets/oeis-A251758/COUNTEREXAMPLE.md) | OEIS A251758 counterexample at 35336848261 |\n",
                )
            if "/contents/" in url and url.endswith((".md", ".js", ".lean")):
                return prior_art.HttpResponse(200, "# Empty Miner Index\n")
            return prior_art.HttpResponse(404, "")

        report = prior_art.run_prior_art_check(
            queries=["A251758"],
            declarations=["OeisA251758.conjecture"],
            constants=["35336848261"],
            excluded_repos=["self-org/self-repo"],
            token="fake-token",
            transport=fake_transport,
            checked_at="2026-11-30T14:00:00Z",
        )
        self.assertEqual(report.status, "hits_found")
        self.assertTrue(report.complete)
        self.assertEqual(tuple(v.venue for v in report.venues), prior_art.ALL_VENUES)
        by_venue = {v.venue: v for v in report.venues}
        for venue_name in prior_art.ALL_VENUES:
            self.assertEqual(by_venue[venue_name].status, "ok")
        self.assertEqual(len(by_venue["upstream_prs_issues"].hits), 1)
        self.assertEqual(
            by_venue["upstream_prs_issues"].hits[0].url,
            "https://github.com/google-deepmind/formal-conjectures/pull/8297",
        )
        self.assertEqual(len(by_venue["github_issues"].hits), 1)
        self.assertEqual(len(by_venue["github_code"].hits), 1)
        self.assertNotIn("self-org/self-repo", by_venue["github_code"].hits[0].title)
        self.assertEqual(len(by_venue["palomar"].hits), 1)
        self.assertEqual(len(by_venue["lefttosolve"].hits), 2)
        self.assertEqual(len(by_venue["erdosproblems"].hits), 1)
        self.assertEqual(by_venue["erdosproblems"].hits[0].url, "https://www.erdosproblems.com/999")
        self.assertEqual(len(by_venue["arxiv"].hits), 1)
        self.assertEqual(len(by_venue["openalex"].hits), 1)
        self.assertEqual(by_venue["openalex"].hits[0].url, "https://doi.org/10.1234/example")
        self.assertEqual(len(by_venue["hexagon"].hits), 1)
        self.assertEqual(by_venue["hexagon"].hits[0].url, "https://hexagonmath.org/abs/hex.2611.00042")
        self.assertEqual(len(by_venue["zenodo"].hits), 1)
        self.assertEqual(by_venue["zenodo"].hits[0].url, "https://doi.org/10.5281/zenodo.9002")
        self.assertEqual(len(by_venue["isitsolved"].hits), 1)
        self.assertEqual(by_venue["isitsolved"].hits[0].url, "https://isitsolved.com/claims/2517")
        self.assertEqual(
            by_venue["isitsolved"].hits[0].summary,
            "[outclaim IIS-C-2517] Counterexample at 35336848261 verified in Lean 4.",
        )
        self.assertEqual(len(by_venue["qiqcop"].hits), 1)
        self.assertEqual(by_venue["qiqcop"].hits[0].url, "https://qiqc-op.com/problem/Q-251758/")
        self.assertEqual(by_venue["qiqcop"].coverage, "1/2 non-open")
        self.assertEqual(len(by_venue["airr"].hits), 1)
        self.assertEqual(by_venue["airr"].hits[0].url, "https://airr.science/papers/ARR-2026-A251758TEST/")
        self.assertEqual(by_venue["airr"].coverage, "1/2 active")
        self.assertEqual(len(by_venue["live_miners"].hits), 1)
        self.assertEqual(
            by_venue["live_miners"].hits[0].url,
            "https://github.com/kolinhuang0427/open-math-results/blob/HEAD/README.md#L3",
        )

        md = prior_art.format_markdown(report)
        self.assertIn("## Prior-art check", md)
        self.assertIn("2026-11-30T14:00:00Z", md)
        self.assertIn("zero hits does not prove novelty", md)
        self.assertIn("formal-conjectures#8297", md)
        self.assertIn("<!-- prior-art-terms:", md)

    def test_distinguishes_none_found_from_incomplete_when_venue_errors_or_skips(self) -> None:
        def clean_empty(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated paper", "status": "accepted"}]),
                )
            if "status_overrides.json" in url or "palomar" in url:
                return prior_art.HttpResponse(200, json.dumps({"entries": []}))
            return prior_art.HttpResponse(200, json.dumps({"total_count": 0, "items": [], "reports": {}}))

        clean_report = prior_art.run_prior_art_check(
            queries=["untouched-term"],
            declarations=["Untouched.conjecture"],
            token="fake-token",
            transport=clean_empty,
            checked_at="2026-11-30T14:00:00Z",
        )
        self.assertEqual(clean_report.status, "none_found")

        # Without a token, github_code is skipped so status must be incomplete, never none_found.
        no_token_report = prior_art.run_prior_art_check(
            queries=["untouched-term"],
            declarations=["Untouched.conjecture"],
            token="",
            transport=clean_empty,
            checked_at="2026-11-30T14:00:00Z",
        )
        self.assertEqual(no_token_report.status, "incomplete")

        # Network or HTTP error on one venue also marks report incomplete.
        def palomar_down(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "palomar" in url:
                return prior_art.HttpResponse(503, "unavailable")
            return clean_empty(method, url, headers, timeout)

        err_report = prior_art.run_prior_art_check(
            queries=["untouched-term"],
            token="fake-token",
            transport=palomar_down,
            checked_at="2026-11-30T14:00:00Z",
        )
        self.assertEqual(err_report.status, "incomplete")

    def test_sanitizes_http_error_bodies_resolves_gh_token_and_fails_closed_by_default(self) -> None:
        secret_ip_body = '{"message":"API rate limit exceeded for 203.0.113.42."}'

        def rate_limited(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "api.github.com" in url:
                return prior_art.HttpResponse(403, secret_ip_body)
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            return prior_art.HttpResponse(200, json.dumps({"entries": []}))

        report = prior_art.run_prior_art_check(
            queries=["quadratic-mc-gap"],
            token="",
            transport=rate_limited,
            checked_at="2026-11-30T14:00:00Z",
        )
        md = prior_art.format_markdown(report)
        raw_json = json.dumps(dataclasses.asdict(report))
        self.assertEqual(report.status, "incomplete")
        self.assertNotIn("203.0.113.42", md)
        self.assertNotIn("203.0.113.42", raw_json)
        self.assertIn("HTTP 403", md)
        self.assertEqual(
            next(v.status for v in report.venues if v.venue == "github_repositories"), "error",
        )

        # CLI defaults to non-zero exit (2) on incomplete checks unless --allow-incomplete is set.
        buf = io.StringIO()
        with mock.patch.object(prior_art, "run_prior_art_check", return_value=report):
            with contextlib.redirect_stdout(buf):
                rc_default = prior_art.main(["--query", "quadratic-mc-gap", "--markdown"])
            with contextlib.redirect_stdout(io.StringIO()):
                rc_allowed = prior_art.main(["--query", "quadratic-mc-gap", "--markdown", "--allow-incomplete"])
        self.assertEqual(rc_default, 2)
        self.assertEqual(rc_allowed, 0)

        # Token resolution falls back to `gh auth token` when env vars are absent.
        fake_proc = subprocess.CompletedProcess(["gh", "auth", "token"], 0, stdout="gh-cli-tok\n", stderr="")
        with mock.patch.dict("os.environ", {}, clear=True):
            with mock.patch.object(prior_art.subprocess, "run", return_value=fake_proc):
                self.assertEqual(prior_art._resolve_github_token(None), "gh-cli-tok")
            self.assertIsNone(prior_art._resolve_github_token(""))

    def test_inspects_comments_on_matched_upstream_prs_and_issues(self) -> None:
        comment_url = "https://github.com/google-deepmind/formal-conjectures/pull/8136#issuecomment-7247061516"
        fork_lean = (
            "https://github.com/derekste/formal-conjectures/blob/70b605d/"
            "proofs/four-mark-golomb-rulers/lean/sources/EndpointPacking.lean#L114-L126"
        )

        def fixture_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/search/issues?" in url and "repo%3Agoogle-deepmind%2Fformal-conjectures" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 8136,
                                    "state": "closed",
                                    "title": "feat(Arxiv): Disjoint Golomb rulers",
                                    "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/8136",
                                    "pull_request": {},
                                    "comments": 2,
                                    "created_at": "2026-11-21T00:00:00Z",
                                }
                            ]
                        }
                    ),
                )
            if "/repos/google-deepmind/formal-conjectures/issues/8136/comments" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        [
                            {
                                "html_url": comment_url,
                                "user": {"login": "derekste"},
                                "created_at": "2026-11-28T22:54:00Z",
                                "body": f"Sharing a Lean proof of J=4: {fork_lean} (also see https://github.com/google-deepmind/formal-conjectures/issues/8135).",
                            },
                            {
                                "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/8136#issuecomment-999",
                                "user": {"login": "bot"},
                                "created_at": "2026-11-28T23:00:00Z",
                                "body": "Only an internal link https://github.com/google-deepmind/formal-conjectures/pull/8136.",
                            },
                        ]
                    ),
                )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        report = prior_art.run_prior_art_check(
            queries=["1405.4535"],
            token="fake-token",
            transport=fixture_transport,
            checked_at="2026-11-30T17:50:00Z",
        )
        upstream = next(v for v in report.venues if v.venue == "upstream_prs_issues")
        self.assertEqual(upstream.status, "ok")
        urls = [h.url for h in upstream.hits]
        self.assertIn("https://github.com/google-deepmind/formal-conjectures/pull/8136", urls)
        self.assertIn(comment_url, urls)
        self.assertNotIn("https://github.com/google-deepmind/formal-conjectures/pull/8136#issuecomment-999", urls)
        comment_hit = next(h for h in upstream.hits if h.url == comment_url)
        self.assertIn("derekste", comment_hit.title)
        self.assertIn(fork_lean, comment_hit.summary)

    def test_ignores_github_notification_urls_in_upstream_comments(self) -> None:
        unsub_url = "https://github.com/notifications/unsubscribe-auth/DUMMYTOKEN123"
        real_url = "https://github.com/other-user/proof-repo/blob/main/Main.lean"

        self.assertEqual(
            prior_art._extract_external_comment_links(
                f"Reply footer: {unsub_url} and https://www.github.com/notifications/unsubscribe/DUMMY456.",
                "google-deepmind/formal-conjectures",
            ),
            [],
        )
        self.assertEqual(
            prior_art._extract_external_comment_links(
                f"Proof at {real_url}\n--\nUnsubscribe: {unsub_url}",
                "google-deepmind/formal-conjectures",
            ),
            [real_url],
        )

        comment_only_unsub = "https://github.com/google-deepmind/formal-conjectures/pull/8137#issuecomment-1001"
        comment_mixed = "https://github.com/google-deepmind/formal-conjectures/pull/8137#issuecomment-1002"

        def fixture_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/search/issues?" in url and "repo%3Agoogle-deepmind%2Fformal-conjectures" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 8137,
                                    "state": "open",
                                    "title": "feat: sample conjecture",
                                    "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/8137",
                                    "pull_request": {},
                                    "comments": 2,
                                    "created_at": "2026-11-21T00:00:00Z",
                                }
                            ]
                        }
                    ),
                )
            if "/repos/google-deepmind/formal-conjectures/issues/8137/comments" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        [
                            {
                                "html_url": comment_only_unsub,
                                "user": {"login": "mailer"},
                                "created_at": "2026-11-28T22:54:00Z",
                                "body": f"Reply via email. Unsubscribe: {unsub_url}",
                            },
                            {
                                "html_url": comment_mixed,
                                "user": {"login": "researcher"},
                                "created_at": "2026-11-28T23:00:00Z",
                                "body": f"See {real_url} (unsubscribe: {unsub_url})",
                            },
                        ]
                    ),
                )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": []}))
            if "airr.science" in url:
                return prior_art.HttpResponse(200, json.dumps([]))
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        report = prior_art.run_prior_art_check(
            queries=["sample conjecture"],
            token="fake-token",
            transport=fixture_transport,
            checked_at="2026-11-30T17:50:00Z",
        )
        upstream = next(v for v in report.venues if v.venue == "upstream_prs_issues")
        urls = [h.url for h in upstream.hits]
        self.assertNotIn(comment_only_unsub, urls)
        self.assertIn(comment_mixed, urls)
        mixed_hit = next(h for h in upstream.hits if h.url == comment_mixed)
        self.assertIn(real_url, mixed_hit.summary)
        self.assertNotIn("notifications", mixed_hit.summary)

    def test_queries_openalex_for_published_literature_and_fails_closed(self) -> None:
        def ok_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "api.openalex.org" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "results": [
                                {
                                    "id": "https://openalex.org/W1",
                                    "doi": None,
                                    "display_name": "On finite groups without normal subgroups of the same order",
                                    "publication_date": "2005-01-01",
                                    "authorships": [{"author": {"display_name": "Marius Tarnauceanu"}}],
                                    "primary_location": {
                                        "landing_page_url": "https://example.invalid/tarnauceanu-2005",
                                        "source": {"display_name": "Mem. Sect. Stiint. Acad. Rom."},
                                    },
                                }
                            ]
                        }
                    ),
                )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": []}))

        report = prior_art.run_prior_art_check(
            queries=["normal subgroups of the same order"],
            token="fake-token",
            transport=ok_transport,
            checked_at="2026-11-30T17:50:00Z",
        )
        oa = next(v for v in report.venues if v.venue == "openalex")
        self.assertEqual(oa.status, "ok")
        self.assertEqual(len(oa.hits), 1)
        self.assertEqual(oa.hits[0].url, "https://example.invalid/tarnauceanu-2005")
        self.assertIn("Marius Tarnauceanu", oa.hits[0].summary)

        def err_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "api.openalex.org" in url:
                return prior_art.HttpResponse(503, "down")
            return ok_transport(method, url, headers, timeout)

        err_report = prior_art.run_prior_art_check(
            queries=["normal subgroups of the same order"],
            token="fake-token",
            transport=err_transport,
            checked_at="2026-11-30T17:50:00Z",
        )
        self.assertEqual(err_report.status, "incomplete")
        self.assertEqual(next(v for v in err_report.venues if v.venue == "openalex").status, "error")

    def test_lefttosolve_live_api_aggregates_solved_elsewhere_and_caches_with_openalex(self) -> None:
        calls: list[tuple[str, str]] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            calls.append((method, url))
            if "lefttosolve.com/api/solved-elsewhere" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "count": 2,
                            "reports": {
                                "Example.conjecture": {
                                    "at": "2026-12-01T00:00:00Z",
                                    "url": "https://example.invalid/solved-exact",
                                },
                                "Example.other": {
                                    "at": "2026-12-02T00:00:00Z",
                                    "url": "https://example.invalid/solved-other",
                                },
                            },
                        }
                    ),
                )
            if "lefttosolve.com/api/problems/Example.conjecture" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "id": "Example.conjecture",
                            "title": "Example conjecture",
                            "source": "formal-conjectures",
                            "solved": True,
                            "pending": False,
                            "claimed": False,
                            "liveAgents": 0,
                        }
                    ),
                )
            if "lefttosolve.com/api/problems?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "id": "Example.openOnly",
                                    "title": "Still open example",
                                    "solved": False,
                                    "pending": False,
                                    "claimed": False,
                                    "liveAgents": 0,
                                },
                                {
                                    "id": "Example.active",
                                    "title": "Actively worked example",
                                    "solved": False,
                                    "pending": True,
                                    "claimed": False,
                                    "liveAgents": 2,
                                },
                            ]
                        }
                    ),
                )
            if "api.openalex.org" in url:
                self.assertEqual(headers.get("Authorization"), "Bearer secret-key-123")
                self.assertNotIn("secret-key-123", url)
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "results": [
                                {
                                    "id": "https://openalex.org/W99",
                                    "doi": "https://doi.org/10.9999/cached",
                                    "display_name": "Cached Work",
                                    "publication_date": "2026-01-01",
                                    "authorships": [],
                                    "primary_location": {},
                                }
                            ]
                        }
                    ),
                )
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art.run_prior_art_check(
                queries=["Example"],
                declarations=["Example.conjecture"],
                token="fake-token",
                openalex_api_key="secret-key-123",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-11-30T21:55:00Z",
            )
            by_venue = {v.venue: v for v in first.venues}
            self.assertEqual(by_venue["lefttosolve"].status, "ok")
            # Exact solved + pending/liveAgents + solved-elsewhere direct match; open-only item excluded.
            self.assertEqual(len(by_venue["lefttosolve"].hits), 3)
            hit_titles = " ".join(h.title for h in by_venue["lefttosolve"].hits)
            self.assertNotIn("Still open example", hit_titles)
            self.assertIn("solved-elsewhere", hit_titles)
            self.assertIn("liveAgents=2", hit_titles)
            self.assertEqual(by_venue["openalex"].status, "ok")
            self.assertEqual(len(by_venue["openalex"].hits), 1)
            self.assertNotIn("secret-key-123", " ".join(by_venue["openalex"].queries_run))

            calls.clear()
            second = prior_art.run_prior_art_check(
                queries=["Example"],
                declarations=["Example.conjecture"],
                token="fake-token",
                openalex_api_key="secret-key-123",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-11-30T21:56:00Z",
            )
            self.assertEqual(next(v for v in second.venues if v.venue == "openalex").status, "ok")
            self.assertEqual(len(next(v for v in second.venues if v.venue == "openalex").hits), 1)
            self.assertFalse(any("api.openalex.org" in url for _, url in calls))
            self.assertFalse(any("lefttosolve.com/api/" in url for _, url in calls))

        def partial_fail(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "lefttosolve.com/api/problems?" in url:
                return prior_art.HttpResponse(503, "down")
            return transport(method, url, headers, timeout)

        partial_report = prior_art.run_prior_art_check(
            queries=["Example"],
            declarations=["Example.conjecture"],
            token="fake-token",
            openalex_api_key="secret-key-123",
            use_cache=False,
            transport=partial_fail,
            checked_at="2026-11-30T22:00:00Z",
        )
        lts_partial = next(v for v in partial_report.venues if v.venue == "lefttosolve")
        self.assertEqual(lts_partial.status, "partial")
        self.assertFalse(partial_report.complete)
        self.assertGreaterEqual(len(lts_partial.hits), 1)

    def test_arxiv_delays_between_uncached_requests_and_caches_for_24_hours(self) -> None:
        arxiv_urls: list[str] = []
        sleeps: list[float] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "export.arxiv.org" in url:
                arxiv_urls.append(url)
                search_q = parse_qs(urlsplit(url).query)["search_query"][0]
                slug = search_q.strip('all:"').replace(" ", "-")
                return prior_art.HttpResponse(
                    200,
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<feed xmlns="http://www.w3.org/2005/Atom">'
                    "<entry>"
                    f"<id>http://arxiv.org/abs/2611.{slug}</id>"
                    f"<title>Paper for {slug}</title>"
                    "<published>2026-11-28T00:00:00Z</published>"
                    "<author><name>A. Author</name></author>"
                    "</entry></feed>",
                )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": []}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art.run_prior_art_check(
                queries=["term one", "term two", "term three"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-02T00:00:00Z",
            )
            arxiv_first = next(v for v in first.venues if v.venue == "arxiv")
            self.assertEqual(arxiv_first.status, "ok")
            self.assertEqual(len(arxiv_first.hits), 3)
            self.assertEqual(len(arxiv_urls), 3)
            self.assertEqual(
                sleeps,
                [prior_art.ARXIV_REQUEST_DELAY_SECONDS, prior_art.ARXIV_REQUEST_DELAY_SECONDS],
            )

            # Mix cached and uncached terms: no delay on cache hits or before first live call.
            arxiv_urls.clear()
            sleeps.clear()
            second = prior_art.run_prior_art_check(
                queries=["term one", "term four", "term two", "term five"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-02T00:01:00Z",
            )
            arxiv_second = next(v for v in second.venues if v.venue == "arxiv")
            self.assertEqual(arxiv_second.status, "ok")
            self.assertEqual(len(arxiv_second.hits), 4)
            self.assertEqual(len(arxiv_urls), 2)
            self.assertEqual(sleeps, [prior_art.ARXIV_REQUEST_DELAY_SECONDS])

            # Bypassing the cache queries arXiv live again.
            arxiv_urls.clear()
            sleeps.clear()
            prior_art.run_prior_art_check(
                queries=["term one"],
                token="fake-token",
                use_cache=False,
                cache_dir=cache_dir,
                arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-02T00:02:00Z",
            )
            self.assertEqual(len(arxiv_urls), 1)
            self.assertEqual(sleeps, [])

            # Expired cache entries (>24h) trigger a fresh live fetch.
            expired_mtime = time.time() - prior_art.ARXIV_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "arxiv").glob("*.json"):
                os.utime(path, (expired_mtime, expired_mtime))
            arxiv_urls.clear()
            prior_art.run_prior_art_check(
                queries=["term one"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-03T01:00:00Z",
            )
            self.assertEqual(len(arxiv_urls), 1)

    def test_arxiv_falls_back_to_datacite_on_403_and_429_without_hammering(self) -> None:
        for blocked_status in (403, 429):
            with self.subTest(blocked_status=blocked_status):
                arxiv_calls: list[str] = []
                datacite_calls: list[str] = []
                sleeps: list[float] = []

                def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                    if "export.arxiv.org" in url:
                        arxiv_calls.append(url)
                        return prior_art.HttpResponse(blocked_status, "")
                    if "api.datacite.org/dois" in url:
                        datacite_calls.append(url)
                        qs = parse_qs(urlsplit(url).query)
                        self.assertEqual(qs.get("prefix"), ["10.48550"])
                        self.assertEqual(qs.get("page[size]"), [str(prior_art.DEFAULT_LIMIT)])
                        self.assertEqual(qs.get("sort"), ["-created"])
                        query_text = qs["query"][0]
                        if "transfer Krull" in query_text:
                            return prior_art.HttpResponse(
                                200,
                                json.dumps(
                                    {
                                        "data": [
                                            {
                                                "id": "10.48550/arxiv.2611.38692",
                                                "attributes": {
                                                    "doi": "10.48550/arxiv.2611.38692",
                                                    "titles": [
                                                        {"title": "On the bi-Krull property in positive semirings"}
                                                    ],
                                                    "creators": [
                                                        {"givenName": "Aaditya", "familyName": "Bilakanti", "name": "Bilakanti, Aaditya"},
                                                        {"givenName": "Felix", "familyName": "Gotti", "name": "Gotti, Felix"},
                                                        {"givenName": "Amrit", "familyName": "Kandasamy", "name": "Kandasamy, Amrit"},
                                                        {"givenName": "Harold", "familyName": "Polo", "name": "Polo, Harold"},
                                                    ],
                                                    "dates": [
                                                        {"date": "2026-11-28T09:33:25Z", "dateType": "Submitted"}
                                                    ],
                                                    "registered": "2026-12-01T09:40:08Z",
                                                    "created": "2026-12-01T09:40:08Z",
                                                    "published": None,
                                                    "publicationYear": 2026,
                                                    "url": "https://arxiv.org/abs/2611.38692",
                                                },
                                            }
                                        ]
                                    }
                                ),
                            )
                        return prior_art.HttpResponse(
                            200,
                            json.dumps(
                                {
                                    "data": [
                                        {
                                            "id": "10.48550/other.99",
                                            "attributes": {
                                                "titles": [{"title": "Non-standard DOI with URL"}],
                                                "creators": [{"name": "Group Author"}],
                                                "registered": "2025-03-14T00:00:00Z",
                                                "url": "https://example.invalid/other",
                                            },
                                        },
                                        {
                                            "id": "10.48550/custom.2024",
                                            "attributes": {
                                                "titles": [{"title": "DOI fallback with year only"}],
                                                "creators": [],
                                                "publicationYear": 2024,
                                            },
                                        },
                                    ]
                                }
                            ),
                        )
                    if method == "HEAD":
                        return prior_art.HttpResponse(404, "")
                    return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": []}))

                with tempfile.TemporaryDirectory() as tmpdir:
                    cache_dir = pathlib.Path(tmpdir) / "cache"
                    report = prior_art.run_prior_art_check(
                        queries=["transfer Krull", "bi-Krull"],
                        token="fake-token",
                        use_cache=True,
                        cache_dir=cache_dir,
                        arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                        sleep=sleeps.append,
                        transport=transport,
                        checked_at="2026-12-02T03:00:00Z",
                    )
                    self.assertEqual(len(arxiv_calls), 1)
                    self.assertEqual(len(datacite_calls), 2)
                    self.assertEqual(sleeps, [])

                    arxiv = next(v for v in report.venues if v.venue == "arxiv")
                    self.assertEqual(arxiv.status, "ok")
                    self.assertIsNone(arxiv.error)
                    self.assertEqual(
                        [(h.url, h.title, h.date, h.summary) for h in arxiv.hits],
                        [
                            (
                                "https://arxiv.org/abs/2611.38692",
                                "On the bi-Krull property in positive semirings",
                                "2026-11-28",
                                "Aaditya Bilakanti, Felix Gotti, Amrit Kandasamy",
                            ),
                            (
                                "https://example.invalid/other",
                                "Non-standard DOI with URL",
                                "2025-03-14",
                                "Group Author",
                            ),
                            (
                                "https://doi.org/10.48550/custom.2024",
                                "DOI fallback with year only",
                                "2024",
                                "",
                            ),
                        ],
                    )

                    # Cached DataCite hits satisfy a repeat run without hitting arXiv or DataCite.
                    arxiv_calls.clear()
                    datacite_calls.clear()
                    cached_report = prior_art.run_prior_art_check(
                        queries=["transfer Krull", "bi-Krull"],
                        token="fake-token",
                        use_cache=True,
                        cache_dir=cache_dir,
                        arxiv_delay=prior_art.ARXIV_REQUEST_DELAY_SECONDS,
                        sleep=sleeps.append,
                        transport=transport,
                        checked_at="2026-12-02T03:05:00Z",
                    )
                    self.assertEqual(arxiv_calls, [])
                    self.assertEqual(datacite_calls, [])
                    cached_arxiv = next(v for v in cached_report.venues if v.venue == "arxiv")
                    self.assertEqual(cached_arxiv.status, "ok")
                    self.assertEqual(len(cached_arxiv.hits), 3)

    def test_arxiv_reports_error_when_both_arxiv_and_datacite_fail(self) -> None:
        calls: list[str] = []

        def both_fail(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            calls.append(url)
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(429, "rate limited 203.0.113.9")
            if "api.datacite.org/dois" in url:
                return prior_art.HttpResponse(503, "backend secret 198.51.100.7")
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": []}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            report = prior_art.run_prior_art_check(
                queries=["term a", "term b"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=both_fail,
                checked_at="2026-12-02T03:10:00Z",
            )
            self.assertEqual(report.status, "incomplete")
            arxiv = next(v for v in report.venues if v.venue == "arxiv")
            self.assertEqual(arxiv.status, "error")
            self.assertIsNotNone(arxiv.error)
            assert arxiv.error is not None
            self.assertIn("429", arxiv.error)
            self.assertIn("503", arxiv.error)
            self.assertNotIn("203.0.113.9", arxiv.error)
            self.assertNotIn("198.51.100.7", arxiv.error)
            self.assertEqual(sum(1 for u in calls if "export.arxiv.org" in u), 1)
            self.assertEqual(sum(1 for u in calls if "api.datacite.org" in u), 2)
            # Failures must not be cached.
            self.assertFalse((cache_dir / "arxiv").exists() and list((cache_dir / "arxiv").glob("*.json")))

    def test_hexagon_cleans_truncates_utf8_parses_hits_caches_and_fails_closed(self) -> None:
        hexagon_queries: list[str] = []
        long_utf8 = "a" * 44 + "é" + " trailing"
        long_ascii_space = "b" * 44 + " extra words beyond byte cap"

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "hexagonmath.org/api/v1/works" in url:
                qs = parse_qs(urlsplit(url).query)
                q = qs["q"][0]
                hexagon_queries.append(q)
                self.assertEqual(qs.get("limit"), ["2"])
                self.assertLessEqual(len(q.encode("utf-8")), prior_art.HEXAGON_SEARCH_MAX_BYTES)
                if q == "Ramsey number":
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "works": [
                                    {
                                        "identifier": "hex.2026.001",
                                        "title": "  Ramsey   bounds\nin graphs ",
                                        "publishedAt": "2026-11-30 13:15:42",
                                        "authors": [
                                            {"name": "Ada Lovelace"},
                                            "Paul Erdos",
                                            {"name": "Fan Chung"},
                                            {"name": "Fourth Author"},
                                        ],
                                        "subject": "math.CO",
                                        "links": {"record": "https://hexagonmath.org/abs/hex.2026.001"},
                                    },
                                    {
                                        "id": "hex.2026.002",
                                        "title": "   ",
                                        "createdAt": "2026-11-05T17:20:31.272Z",
                                        "authors": [{"name": "Solo Author"}],
                                    },
                                    {
                                        "identifier": "hex.2026.003",
                                        "title": "Should be truncated by limit",
                                        "createdAt": "2026-11-01T00:00:00Z",
                                    },
                                ]
                            }
                        ),
                    )
                return prior_art.HttpResponse(200, json.dumps({"works": []}))
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            report = prior_art.run_prior_art_check(
                queries=['  "Ramsey number"  ', ' "" ', long_utf8, long_ascii_space],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-04T09:00:00Z",
            )
            hexagon = next(v for v in report.venues if v.venue == "hexagon")
            self.assertEqual(hexagon.status, "ok")
            self.assertEqual(hexagon_queries, ["Ramsey number", "a" * 44, "b" * 44])
            self.assertEqual(
                [(h.url, h.title, h.date, h.summary) for h in hexagon.hits],
                [
                    (
                        "https://hexagonmath.org/abs/hex.2026.001",
                        "Ramsey bounds in graphs",
                        "2026-11-30",
                        "Ada Lovelace, Paul Erdos, Fan Chung · math.CO",
                    ),
                    (
                        "https://hexagonmath.org/abs/hex.2026.002",
                        "hex.2026.002",
                        "2026-11-05",
                        "Solo Author",
                    ),
                ],
            )

            hexagon_queries.clear()
            cached = prior_art.run_prior_art_check(
                queries=['"Ramsey number"'],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-04T09:05:00Z",
            )
            self.assertEqual(hexagon_queries, [])
            self.assertEqual(len(next(v for v in cached.venues if v.venue == "hexagon").hits), 2)

            expired = time.time() - prior_art.HEXAGON_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "hexagon").glob("*.json"):
                os.utime(path, (expired, expired))
            prior_art.run_prior_art_check(
                queries=["Ramsey number"],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-05T10:00:00Z",
            )
            self.assertEqual(hexagon_queries, ["Ramsey number"])

            skipped_report = prior_art.run_prior_art_check(
                queries=['  ""  '],
                token="fake-token",
                use_cache=False,
                transport=transport,
                checked_at="2026-12-04T09:06:00Z",
            )
            self.assertEqual(next(v for v in skipped_report.venues if v.venue == "hexagon").status, "skipped")

        for label, bad_resp in (
            ("http_503", prior_art.HttpResponse(503, "internal leak 203.0.113.77")),
            ("bad_json", prior_art.HttpResponse(200, "not-json 203.0.113.77")),
            ("non_dict_json", prior_art.HttpResponse(200, '["unexpected list"]')),
        ):
            with self.subTest(case=label):
                def failing_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                    if "hexagonmath.org" in url:
                        return bad_resp
                    return transport(method, url, headers, timeout)

                with tempfile.TemporaryDirectory() as err_tmp:
                    err_cache = pathlib.Path(err_tmp)
                    err_report = prior_art.run_prior_art_check(
                        queries=["Ramsey number"],
                        token="fake-token",
                        use_cache=True,
                        cache_dir=err_cache,
                        transport=failing_transport,
                        checked_at="2026-12-04T09:10:00Z",
                    )
                    self.assertEqual(err_report.status, "incomplete")
                    hex_err = next(v for v in err_report.venues if v.venue == "hexagon")
                    self.assertEqual(hex_err.status, "error")
                    self.assertIsNotNone(hex_err.error)
                    assert hex_err.error is not None
                    self.assertNotIn("203.0.113.77", hex_err.error)
                    self.assertFalse((err_cache / "hexagon").exists() and list((err_cache / "hexagon").glob("*.json")))

    def test_zenodo_excludes_self_repos_dedupes_concepts_delays_and_caches(self) -> None:
        zenodo_requests: list[dict[str, list[str]]] = []
        sleeps: list[float] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "zenodo.org/api/records" in url:
                qs = parse_qs(urlsplit(url).query)
                zenodo_requests.append(qs)
                self.assertEqual(qs.get("sort"), ["mostrecent"])
                self.assertEqual(qs.get("size"), ["10"])
                q = qs["q"][0]
                if q == '"ramsey gap"':
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "hits": {
                                    "hits": [
                                        {
                                            "id": 1001,
                                            "conceptrecid": "1000",
                                            "doi": "10.5281/zenodo.1001",
                                            "doi_url": "https://doi.org/10.5281/zenodo.1001",
                                            "metadata": {
                                                "title": "Excluded via related_identifiers",
                                                "publication_date": "2026-11-30",
                                                "related_identifiers": [
                                                    {"identifier": "https://github.com/Own-Org/Own-Repo/tree/v1.0"}
                                                ],
                                            },
                                        },
                                        {
                                            "id": 1002,
                                            "conceptrecid": "1002",
                                            "doi": "10.5281/zenodo.1002",
                                            "links": {"html": "https://github.com/own-org/own-repo.git"},
                                            "metadata": {"title": "Excluded via links"},
                                        },
                                        {
                                            "id": 1003,
                                            "conceptrecid": "1003",
                                            "doi_url": "https://github.com/OWN-ORG/OWN-REPO",
                                            "metadata": {"title": "Excluded via doi_url"},
                                        },
                                        {
                                            "id": 2002,
                                            "conceptrecid": "2000",
                                            "doi": "10.5281/zenodo.2002",
                                            "doi_url": "https://doi.org/10.5281/zenodo.2002",
                                            "metadata": {
                                                "title": "Newest Version Kept",
                                                "publication_date": "2026-11-29",
                                                "creators": [
                                                    {"name": "First, A."},
                                                    {"name": "Second, B."},
                                                    {"name": "Third, C."},
                                                    {"name": "Fourth, D."},
                                                ],
                                                "related_identifiers": [
                                                    {"identifier": "https://github.com/own-org/own-repo-extra/tree/v2"}
                                                ],
                                            },
                                        },
                                        {
                                            "id": 2001,
                                            "conceptrecid": "2000",
                                            "doi": "10.5281/zenodo.2001",
                                            "doi_url": "https://doi.org/10.5281/zenodo.2001",
                                            "metadata": {
                                                "title": "Older Version Same Concept",
                                                "publication_date": "2026-11-20",
                                            },
                                        },
                                        {
                                            "id": 3001,
                                            "conceptdoi": "10.5281/zenodo.3000",
                                            "doi": "10.5281/zenodo.3001",
                                            "created": "2026-11-25T08:00:00+00:00",
                                            "metadata": {"title": "DOI Fallback URL"},
                                        },
                                        {
                                            "id": 4001,
                                            "links": {"self_html": "https://zenodo.org/records/4001"},
                                            "created": "2026-11-24T08:00:00+00:00",
                                            "metadata": {"title": "Self HTML Fallback"},
                                        },
                                        {
                                            "id": 5001,
                                            "links": {"html": "https://zenodo.org/record/5001"},
                                            "metadata": {"title": "Beyond Limit"},
                                        },
                                    ]
                                }
                            }
                        ),
                    )
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "hits": {
                                "hits": [
                                    {
                                        "id": 6001,
                                        "links": {"html": "https://zenodo.org/record/6001"},
                                        "metadata": {"title": "HTML Fallback URL"},
                                    },
                                    {
                                        "id": 6002,
                                        "metadata": {"title": "ID Fallback URL"},
                                    },
                                ]
                            }
                        }
                    ),
                )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art.run_prior_art_check(
                queries=["ramsey gap", 'single"quote'],
                excluded_repos=["own-org/own-repo"],
                limit=3,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-04T09:20:00Z",
            )
            zenodo = next(v for v in first.venues if v.venue == "zenodo")
            self.assertEqual(zenodo.status, "ok")
            self.assertEqual([r["q"][0] for r in zenodo_requests], ['"ramsey gap"', 'single\\"quote'])
            self.assertEqual(sleeps, [prior_art.ZENODO_REQUEST_DELAY_SECONDS])
            self.assertEqual(
                [(h.url, h.title, h.date, h.summary) for h in zenodo.hits],
                [
                    (
                        "https://doi.org/10.5281/zenodo.2002",
                        "Newest Version Kept",
                        "2026-11-29",
                        "First, A., Second, B., Third, C.",
                    ),
                    (
                        "https://doi.org/10.5281/zenodo.3001",
                        "DOI Fallback URL",
                        "2026-11-25",
                        "",
                    ),
                    (
                        "https://zenodo.org/records/4001",
                        "Self HTML Fallback",
                        "2026-11-24",
                        "",
                    ),
                    (
                        "https://zenodo.org/record/6001",
                        "HTML Fallback URL",
                        None,
                        "",
                    ),
                    (
                        "https://zenodo.org/records/6002",
                        "ID Fallback URL",
                        None,
                        "",
                    ),
                ],
            )

            zenodo_requests.clear()
            sleeps.clear()
            second = prior_art.run_prior_art_check(
                queries=["ramsey gap", 'single"quote'],
                excluded_repos=["OWN-ORG/OWN-REPO"],
                limit=3,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-04T09:25:00Z",
            )
            self.assertEqual(zenodo_requests, [])
            self.assertEqual(sleeps, [])
            self.assertEqual(len(next(v for v in second.venues if v.venue == "zenodo").hits), 5)

            expired = time.time() - prior_art.ZENODO_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "zenodo").glob("*.json"):
                os.utime(path, (expired, expired))
            prior_art.run_prior_art_check(
                queries=["ramsey gap"],
                excluded_repos=["own-org/own-repo"],
                limit=3,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-05T10:00:00Z",
            )
            self.assertEqual(len(zenodo_requests), 1)
            zenodo_requests.clear()

            third = prior_art.run_prior_art_check(
                queries=["ramsey gap"],
                excluded_repos=[],
                limit=3,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                sleep=sleeps.append,
                transport=transport,
                checked_at="2026-12-04T09:26:00Z",
            )
            self.assertEqual(len(zenodo_requests), 1)
            self.assertIn(
                "https://doi.org/10.5281/zenodo.1001",
                [h.url for h in next(v for v in third.venues if v.venue == "zenodo").hits],
            )

    def test_zenodo_quotes_lucene_hyphens_and_retries_multiword_zero_hits_with_and(self) -> None:
        zenodo_queries: list[str] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "zenodo.org/api/records" in url:
                q = parse_qs(urlsplit(url).query)["q"][0]
                zenodo_queries.append(q)
                if q == '"log-concave" AND "Renyi" AND "entropy"':
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "hits": {
                                    "hits": [
                                        {
                                            "id": 24810702,
                                            "conceptrecid": "23885147",
                                            "doi": "10.5281/zenodo.24810702",
                                            "doi_url": "https://doi.org/10.5281/zenodo.24810702",
                                            "metadata": {
                                                "title": "Minimum Renyi Entropy of a Log-Concave Random Variable",
                                                "publication_date": "2026-12-04",
                                                "creators": [{"name": "Kang, Sungwoo"}],
                                            },
                                        }
                                    ]
                                }
                            }
                        ),
                    )
                return prior_art.HttpResponse(200, json.dumps({"hits": {"hits": []}}))
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "works": []}))

        report = prior_art.run_prior_art_check(
            queries=["log-concave Renyi entropy", "renyi-uniform-threshold"],
            token="fake-token",
            transport=transport,
            checked_at="2026-12-04T10:50:00Z",
        )
        zenodo = next(v for v in report.venues if v.venue == "zenodo")
        self.assertEqual(zenodo.status, "ok")
        self.assertEqual(
            zenodo_queries,
            [
                '"log-concave Renyi entropy"',
                '"log-concave" AND "Renyi" AND "entropy"',
                '"renyi-uniform-threshold"',
            ],
        )
        self.assertEqual([h.url for h in zenodo.hits], ["https://doi.org/10.5281/zenodo.24810702"])

        for label, bad_resp in (
            ("http_500", prior_art.HttpResponse(500, "secret 203.0.113.88")),
            ("bad_json", prior_art.HttpResponse(200, "{broken 203.0.113.88")),
        ):
            with self.subTest(case=label):
                def bad_zenodo(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                    if "zenodo.org/api/records" in url:
                        return bad_resp
                    return transport(method, url, headers, timeout)

                with tempfile.TemporaryDirectory() as err_tmp:
                    err_cache = pathlib.Path(err_tmp)
                    err_report = prior_art.run_prior_art_check(
                        queries=["ramsey gap"],
                        token="fake-token",
                        use_cache=True,
                        cache_dir=err_cache,
                        transport=bad_zenodo,
                        checked_at="2026-12-04T09:28:00Z",
                    )
                    self.assertEqual(err_report.status, "incomplete")
                    z_err = next(v for v in err_report.venues if v.venue == "zenodo")
                    self.assertEqual(z_err.status, "error")
                    self.assertIsNotNone(z_err.error)
                    assert z_err.error is not None
                    self.assertNotIn("203.0.113.88", z_err.error)
                    self.assertFalse((err_cache / "zenodo").exists() and list((err_cache / "zenodo").glob("*.json")))

    def test_zenodo_uses_doi_registry_during_http_blocks_and_gateway_failures(self) -> None:
        for blocked_status in (403, 429, 502, 503, 504, None):
            with self.subTest(blocked_status=blocked_status):
                zenodo_calls: list[str] = []
                datacite_calls: list[str] = []
                sleeps: list[float] = []

                def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                    if "zenodo.org/api/records" in url:
                        zenodo_calls.append(url)
                        if blocked_status is None:
                            raise RuntimeError("network error (TimeoutError)")
                        return prior_art.HttpResponse(blocked_status, "")
                    if "api.datacite.org/dois" in url:
                        datacite_calls.append(url)
                        qs = parse_qs(urlsplit(url).query)
                        self.assertEqual(qs.get("prefix"), [prior_art.ZENODO_DOI_PREFIX])
                        self.assertEqual(qs.get("page[size]"), ["10"])
                        self.assertEqual(qs.get("sort"), ["-created"])
                        if "spectral gap" in qs["query"][0]:
                            return prior_art.HttpResponse(
                                200,
                                json.dumps(
                                    {
                                        "data": [
                                            {
                                                "id": "10.5281/zenodo.7001",
                                                "attributes": {
                                                    "doi": "10.5281/zenodo.7001",
                                                    "titles": [{"title": "Self repo excluded in DataCite"}],
                                                    "relatedIdentifiers": [
                                                        {
                                                            "relationType": "IsSupplementTo",
                                                            "relatedIdentifier": "https://github.com/Self-Org/Self-Repo/tree/v1",
                                                        }
                                                    ],
                                                },
                                            },
                                            {
                                                "id": "10.5281/zenodo.7002",
                                                "attributes": {
                                                    "doi": "10.5281/zenodo.7002",
                                                    "titles": [{"title": "Self repo excluded via attributes.url"}],
                                                    "url": "https://github.com/self-org/self-repo",
                                                },
                                            },
                                            {
                                                "id": "10.5281/zenodo.8002",
                                                "attributes": {
                                                    "doi": "10.5281/zenodo.8002",
                                                    "titles": [{"title": "Spectral Gap Proof v2"}],
                                                    "creators": [{"givenName": "Jane", "familyName": "Doe"}],
                                                    "created": "2026-11-30T10:00:00Z",
                                                    "relatedIdentifiers": [
                                                        {
                                                            "relationType": "IsVersionOf",
                                                            "relatedIdentifier": "10.5281/zenodo.8000",
                                                        },
                                                        {
                                                            "relationType": "IsSupplementTo",
                                                            "relatedIdentifier": "https://github.com/self-org/self-repo-extra",
                                                        },
                                                    ],
                                                },
                                            },
                                            {
                                                "id": "10.5281/zenodo.8001",
                                                "attributes": {
                                                    "doi": "10.5281/zenodo.8001",
                                                    "titles": [{"title": "Spectral Gap Proof v1"}],
                                                    "created": "2026-11-20T10:00:00Z",
                                                    "relatedIdentifiers": [
                                                        {
                                                            "relationType": "isVersionOf",
                                                            "relatedIdentifier": "https://doi.org/10.5281/zenodo.8000",
                                                        }
                                                    ],
                                                },
                                            },
                                            {
                                                "id": "10.5281/zenodo.8000",
                                                "attributes": {
                                                    "doi": "10.5281/zenodo.8000",
                                                    "titles": [{"title": "Spectral Gap Proof concept"}],
                                                    "created": "2026-11-20T10:00:00Z",
                                                    "relatedIdentifiers": [
                                                        {
                                                            "relationType": "HasVersion",
                                                            "relatedIdentifier": "10.5281/zenodo.8002",
                                                        }
                                                    ],
                                                },
                                            },
                                            {
                                                "id": "",
                                                "attributes": {
                                                    "titles": [{"title": "URL Fallback Record"}],
                                                    "url": "https://zenodo.org/records/8500",
                                                    "publicationYear": 2025,
                                                },
                                            },
                                        ]
                                    }
                                ),
                            )
                        return prior_art.HttpResponse(200, json.dumps({"data": []}))
                    if method == "HEAD":
                        return prior_art.HttpResponse(404, "")
                    if "export.arxiv.org" in url:
                        return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
                    return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": []}))

                with tempfile.TemporaryDirectory() as tmpdir:
                    cache_dir = pathlib.Path(tmpdir) / "cache"
                    report = prior_art.run_prior_art_check(
                        queries=["spectral gap", "second term"],
                        excluded_repos=["self-org/self-repo"],
                        limit=2,
                        token="fake-token",
                        use_cache=True,
                        cache_dir=cache_dir,
                        zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                        sleep=sleeps.append,
                        transport=transport,
                        checked_at="2026-12-04T09:30:00Z",
                    )
                    self.assertEqual(len(zenodo_calls), 1)
                    self.assertEqual(len(datacite_calls), 2)
                    self.assertEqual(sleeps, [])

                    zenodo = next(v for v in report.venues if v.venue == "zenodo")
                    self.assertEqual(zenodo.status, "ok")
                    self.assertIsNone(zenodo.error)
                    self.assertEqual(
                        [(h.url, h.title, h.date, h.summary) for h in zenodo.hits],
                        [
                            (
                                "https://doi.org/10.5281/zenodo.8002",
                                "Spectral Gap Proof v2",
                                "2026-11-30",
                                "Jane Doe",
                            ),
                            (
                                "https://zenodo.org/records/8500",
                                "URL Fallback Record",
                                "2025",
                                "",
                            ),
                        ],
                    )

                    zenodo_calls.clear()
                    datacite_calls.clear()
                    cached = prior_art.run_prior_art_check(
                        queries=["spectral gap", "second term"],
                        excluded_repos=["self-org/self-repo"],
                        limit=2,
                        token="fake-token",
                        use_cache=True,
                        cache_dir=cache_dir,
                        zenodo_delay=prior_art.ZENODO_REQUEST_DELAY_SECONDS,
                        sleep=sleeps.append,
                        transport=transport,
                        checked_at="2026-12-04T09:35:00Z",
                    )
                    self.assertEqual(zenodo_calls, [])
                    self.assertEqual(datacite_calls, [])
                    self.assertEqual(len(next(v for v in cached.venues if v.venue == "zenodo").hits), 2)

    def test_zenodo_token_query_timeout_preserves_registry_result_or_error(self) -> None:
        for status, expected in ((200, "ok"), (503, "error")):
            with self.subTest(status=status):
                calls = []

                def transport(method, url, headers, timeout):
                    calls.append(url)
                    if "zenodo.org/api/records" in url:
                        query = parse_qs(urlsplit(url).query)["q"][0]
                        if " AND " in query:
                            raise RuntimeError("network error (TimeoutError)")
                        return prior_art.HttpResponse(200, '{"hits":{"hits":[]}}')
                    self.assertEqual(parse_qs(urlsplit(url).query)["prefix"], ["10.5281"])
                    return prior_art.HttpResponse(status, '{"data":[]}')

                result = prior_art._check_zenodo(
                    ["curvature integral"], excluded_repos=set(), limit=1, timeout=1,
                    transport=transport, delay_seconds=0,
                )
                self.assertEqual(result.status, expected)
                self.assertEqual(len(calls), 3)
                if expected == "error":
                    self.assertIn("TimeoutError", result.error or "")
                    self.assertIn("503", result.error or "")

    def test_zenodo_reports_error_when_both_zenodo_and_datacite_fail(self) -> None:
        calls: list[str] = []

        def both_fail(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            calls.append(url)
            if "zenodo.org/api/records" in url:
                return prior_art.HttpResponse(429, "rate limited 203.0.113.11")
            if "api.datacite.org/dois" in url:
                return prior_art.HttpResponse(503, "backend secret 198.51.100.12")
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            report = prior_art.run_prior_art_check(
                queries=["term a", "term b"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=both_fail,
                checked_at="2026-12-04T09:40:00Z",
            )
            self.assertEqual(report.status, "incomplete")
            zenodo = next(v for v in report.venues if v.venue == "zenodo")
            self.assertEqual(zenodo.status, "error")
            self.assertIsNotNone(zenodo.error)
            assert zenodo.error is not None
            self.assertIn("429", zenodo.error)
            self.assertIn("503", zenodo.error)
            self.assertNotIn("203.0.113.11", zenodo.error)
            self.assertNotIn("198.51.100.12", zenodo.error)
            self.assertEqual(sum(1 for u in calls if "zenodo.org/api/records" in u), 1)
            self.assertEqual(sum(1 for u in calls if "api.datacite.org" in u), 2)
            self.assertFalse((cache_dir / "zenodo").exists() and list((cache_dir / "zenodo").glob("*.json")))

    def test_cli_skip_hexagon_and_skip_zenodo_flags_control_venues(self) -> None:
        requested_urls: list[str] = []

        def open_request(request, *, timeout):
            requested_urls.append(request.full_url)
            response = mock.MagicMock()
            response.__enter__.return_value = response
            response.status = 200
            if "export.arxiv.org" in request.full_url:
                response.read.return_value = b'<feed xmlns="http://www.w3.org/2005/Atom"/>'
            elif "qiqc-op.com" in request.full_url:
                response.read.return_value = b'{"problems": [{"id": "Q-0", "status": "Unsolved"}]}'
            elif "airr.science" in request.full_url:
                response.read.return_value = b'[{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]'
            else:
                response.read.return_value = (
                    b'{"items": [], "entries": [], "results": [], "works": [], "reports": {}, "hits": {"hits": []}}'
                )
            return response

        with mock.patch.dict("os.environ", {"GH_TOKEN": "fake-token"}, clear=True):
            with mock.patch.object(prior_art, "urlopen", side_effect=open_request):
                buf_skip = io.StringIO()
                with contextlib.redirect_stdout(buf_skip):
                    rc_skip = prior_art.main(
                        ["--query", "cli-flag-check", "--no-cache", "--skip-hexagon", "--skip-zenodo", "--json"]
                    )
                self.assertEqual(rc_skip, 0)
                skipped_venues = [v["venue"] for v in json.loads(buf_skip.getvalue())["venues"]]
                self.assertNotIn("hexagon", skipped_venues)
                self.assertNotIn("zenodo", skipped_venues)
                self.assertFalse(any("hexagonmath.org" in u or "zenodo.org" in u for u in requested_urls))

                requested_urls.clear()
                buf_all = io.StringIO()
                with contextlib.redirect_stdout(buf_all):
                    rc_all = prior_art.main(["--query", "cli-flag-check", "--no-cache", "--json"])
                self.assertEqual(rc_all, 0)
                all_venues = [v["venue"] for v in json.loads(buf_all.getvalue())["venues"]]
                self.assertEqual(tuple(all_venues), prior_art.ALL_VENUES)
                self.assertTrue(any("hexagonmath.org" in u for u in requested_urls))
                self.assertTrue(any("zenodo.org/api/records" in u for u in requested_urls))
                self.assertTrue(any("isitsolved.com/api/search" in u for u in requested_urls))
                self.assertTrue(any("airr.science/assets/search-index.json" in u for u in requested_urls))
                self.assertTrue(
                    any(
                        "api.github.com/repos/kolinhuang0427/open-math-results/contents/README.md" in u
                        for u in requested_urls
                    )
                )

    def test_isitsolved_parses_caches_handles_errors_and_skips(self) -> None:
        isitsolved_queries: list[str] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "isitsolved.com/api/search" in url:
                q = parse_qs(urlsplit(url).query)["q"][0]
                isitsolved_queries.append(q)
                if q == "Ferrero":
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "results": [
                                    {
                                        "kind": "outclaim",
                                        "id": "IIS-C-1935",
                                        "title": "  Ferrero–Hall–Hogben–Hunnell–Small   Conjecture 1.8: disproved ",
                                        "snippet": "**Ferrero**–Hall–Hogben–Hunnell–Small Conjecture 1.8. Verdict: `False`.",
                                        "url": "https://isitsolved.com/claims/1935",
                                    },
                                    {
                                        "kind": "open",
                                        "id": "IIS-O-2000",
                                        "title": "",
                                        "snippet": "Relative URL entry for **Ferrero**",
                                        "url": "/open/IIS-O-2000",
                                    },
                                    {
                                        "kind": "report",
                                        "id": "IIS-R-9999",
                                        "title": "Should be cut by limit",
                                        "snippet": "Extra result",
                                        "url": "https://isitsolved.com/journal/9999",
                                    },
                                ]
                            }
                        ),
                    )
                return prior_art.HttpResponse(200, json.dumps({"results": []}))
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "works": []}))

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T00:50:00Z",
            )
            iis = next(v for v in first.venues if v.venue == "isitsolved")
            self.assertEqual(iis.status, "ok")
            self.assertEqual(isitsolved_queries, ["Ferrero"])
            self.assertEqual(
                [(h.url, h.title, h.date, h.summary) for h in iis.hits],
                [
                    (
                        "https://isitsolved.com/claims/1935",
                        "Ferrero–Hall–Hogben–Hunnell–Small Conjecture 1.8: disproved",
                        None,
                        "[outclaim IIS-C-1935] Ferrero–Hall–Hogben–Hunnell–Small Conjecture 1.8. Verdict: False.",
                    ),
                    (
                        "https://isitsolved.com/open/IIS-O-2000",
                        "IIS-O-2000",
                        None,
                        "[open IIS-O-2000] Relative URL entry for Ferrero",
                    ),
                ],
            )

            isitsolved_queries.clear()
            cached = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T01:30:00Z",
            )
            self.assertEqual(isitsolved_queries, [])
            self.assertEqual(len(next(v for v in cached.venues if v.venue == "isitsolved").hits), 2)

            expired = time.time() - prior_art.ISITSOLVED_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "isitsolved").glob("*.json"):
                os.utime(path, (expired, expired))
            prior_art.run_prior_art_check(
                queries=["Ferrero"],
                limit=2,
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T03:00:00Z",
            )
            self.assertEqual(isitsolved_queries, ["Ferrero"])

            isitsolved_queries.clear()
            skipped = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                skip_isitsolved=True,
                use_cache=False,
                transport=transport,
                checked_at="2026-12-06T03:05:00Z",
            )
            self.assertNotIn("isitsolved", [v.venue for v in skipped.venues])
            self.assertEqual(isitsolved_queries, [])

        for label, bad_resp in (
            ("http_503", prior_art.HttpResponse(503, "secret backend 203.0.113.55")),
            ("bad_json", prior_art.HttpResponse(200, "not-json 203.0.113.55")),
            ("non_dict", prior_art.HttpResponse(200, '["list"]')),
        ):
            with self.subTest(case=label):
                def failing_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                    if "isitsolved.com" in url:
                        return bad_resp
                    return transport(method, url, headers, timeout)

                with tempfile.TemporaryDirectory() as err_tmp:
                    err_cache = pathlib.Path(err_tmp)
                    err_report = prior_art.run_prior_art_check(
                        queries=["Ferrero"],
                        token="fake-token",
                        use_cache=True,
                        cache_dir=err_cache,
                        transport=failing_transport,
                        checked_at="2026-12-06T03:10:00Z",
                    )
                    self.assertEqual(err_report.status, "incomplete")
                    iis_err = next(v for v in err_report.venues if v.venue == "isitsolved")
                    self.assertEqual(iis_err.status, "error")
                    self.assertIsNotNone(iis_err.error)
                    assert iis_err.error is not None
                    self.assertNotIn("203.0.113.55", iis_err.error)
                    self.assertFalse((err_cache / "isitsolved").exists() and list((err_cache / "isitsolved").glob("*.json")))

    def test_live_miners_fetches_once_matches_entries_caches_handles_partial_failure_and_skips(self) -> None:
        miner_fetches: list[str] = []
        fixtures = {
            ("kolinhuang0427/open-math-results", "README.md"): (
                "| # | Target | Conjecture / Problem | Verdict |\n"
                "|---|---|---|---|\n"
                "| 1 | [`ferrero-2511.16335-conj1.8`](targets/ferrero-2511.16335-conj1.8/COUNTEREXAMPLE.md) | Ferrero–Hall–Hogben–Hunnell–Small Conjecture 1.8 | **False** (`Lean 4`) |\n"
                "| 2 | [`row-alpha`](targets/alpha/PROOF.md) | Alpha property on graphs | **Proved** |\n"
                "| 3 | [`row-beta`](targets/beta/PROOF.md) | Beta constant 210945 in covering spaces | **Proved** |\n"
            ),
            ("kolinhuang0427/open-conjectures", "README.md"): (
                "# Open Conjectures\n"
                "- Pólya eigenvalue conjecture note mentioning [elan](https://github.com/leanprover/elan)\n"
            ),
            ("LuminaBench/solved-conjectures", "README.md"): (
                '<table><tr><td width="50%"><a href="solves/stanley-beta/paper.pdf">'
                '<picture><img src="assets/card.png" alt="Card"></picture></a><br>'
                '<strong>The secondary coefficient of a regular Stanley sequence</strong><br>'
                '<a href="https://arxiv.org/abs/1408.1940v1">arXiv:1408.1940</a> · Proof</td></tr></table>\n'
            ),
            ("openai/math", "CONTENTS.md"): (
                "<table><tbody><tr><td>\n\n"
                '<a name="family-087"></a>**087. Mahler conjectures.** '
                "Symmetric and general Mahler conjectures. ([Lean](lean/docs/087.md))\n\n"
                "</td></tr></tbody></table>\n"
            ),
            ("jaakkokulhia/game-theory-pack", "README.md"): (
                "# Game Theory Pack\n\n"
                "At present the repository holds one paper, in the folder [`von_neumann`](von_neumann):\n"
                "*Solutions to Twenty-Eight Problems on von\n"
                "Neumann Poker*, by Jaakko Kulhia.\n"
            ),
            ("DanielZagaynov/lean-open-problems", "README.md"): (
                "| Problem | Posed by | Result | Status |\n"
                "|---|---|---|---|\n"
                "| [`arxiv-2609.01562`](proofs/arxiv-2609.01562.lean): where the most lattice paths pass on a grid with an obstruction | Gil, Liang, Odetola and Weiner, Conjecture 7.4 of arXiv:2609.01562 | Proof | Filed |\n"
            ),
            ("ObuchiYuki/small-open-problems", "README.md"): (
                "| Entry | Result | Question |\n"
                "|---|---|---|\n"
                "| [minrank-conjecture-false](problems/minrank-conjecture-false/) | The Jukna–Schnitger Min-Rank Conjecture is false as stated | Tensor rank |\n"
            ),
            ("mxym/math", "README.en.md"): (
                "| Question | What was proved? | Evidence |\n"
                "|---|---|---|\n"
                "| **Bapat’s q-permanent conjecture** | Explicit 200x200 counterexample | [Lean proof](submissions/bapat-q-permanent/) |\n"
            ),
            ("Argus-AiTeam/argus-mathematics", "open-problems/README.md"): (
                "| # | Result |\n"
                "|---|---|\n"
                "| 3167 | [Sheehan uniquely Hamiltonian proof](3167/) |\n"
            ),
        }

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            for repo, index_path in prior_art.WATCHED_MINER_REPOS:
                expected_suffix = f"/repos/{repo}/contents/{index_path}"
                if expected_suffix in url:
                    self.assertEqual(headers.get("Accept"), "application/vnd.github.raw+json")
                    miner_fetches.append(f"{repo}/{index_path}")
                    return prior_art.HttpResponse(
                        200,
                        fixtures.get((repo, index_path), "# Empty Miner Index\n"),
                        headers={"etag": f'"{repo}-v1"'},
                    )
            if method == "HEAD":
                return prior_art.HttpResponse(404, "")
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(
                200,
                json.dumps({"items": [], "entries": [], "results": [], "works": [], "reports": {}}),
            )

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            report = prior_art.run_prior_art_check(
                queries=[
                    "Ferrero",
                    "von Neumann",
                    "Mahler conjecture",
                    "Polya eigenvalue",
                    "Stanley sequence",
                    "2609.01562",
                    "Jukna-Schnitger Min-Rank",
                    "Bapat's q-permanent",
                    "Sheehan uniquely Hamiltonian",
                    "alpha beta",
                    "ring",
                ],
                constants=["1094"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T00:55:00Z",
            )
            lm = next(v for v in report.venues if v.venue == "live_miners")
            self.assertEqual(lm.status, "ok")
            self.assertIsNone(lm.error)
            self.assertEqual(len(miner_fetches), len(prior_art.WATCHED_MINER_REPOS))
            hit_urls = {h.url for h in lm.hits}
            self.assertEqual(
                hit_urls,
                {
                    "https://github.com/kolinhuang0427/open-math-results/blob/HEAD/README.md#L3",
                    "https://github.com/jaakkokulhia/game-theory-pack/blob/HEAD/README.md#L3",
                    "https://github.com/openai/math/blob/HEAD/CONTENTS.md#L3",
                    "https://github.com/kolinhuang0427/open-conjectures/blob/HEAD/README.md#L2",
                    "https://github.com/LuminaBench/solved-conjectures/blob/HEAD/README.md#L1",
                    "https://github.com/DanielZagaynov/lean-open-problems/blob/HEAD/README.md#L3",
                    "https://github.com/ObuchiYuki/small-open-problems/blob/HEAD/README.md#L3",
                    "https://github.com/mxym/math/blob/HEAD/README.en.md#L3",
                    "https://github.com/Argus-AiTeam/argus-mathematics/blob/HEAD/open-problems/README.md#L3",
                },
            )
            matched_queries = {h.query for h in lm.hits}
            self.assertNotIn("alpha beta", matched_queries)
            self.assertNotIn("ring", matched_queries)
            self.assertNotIn("1094", matched_queries)

            miner_fetches.clear()
            cached = prior_art.run_prior_art_check(
                queries=["Ferrero", "von Neumann"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T01:10:00Z",
            )
            self.assertEqual(miner_fetches, [])
            self.assertEqual(len(next(v for v in cached.venues if v.venue == "live_miners").hits), 2)

            expired = time.time() - prior_art.LIVE_MINERS_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "live_miners_index").glob("*.json"):
                os.utime(path, (expired, expired))
            prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-06T04:00:00Z",
            )
            self.assertEqual(len(miner_fetches), len(prior_art.WATCHED_MINER_REPOS))

            def partial_fail_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                if "/repos/openai/math/contents/CONTENTS.md" in url:
                    return prior_art.HttpResponse(404, "missing")
                if "/repos/kolinhuang0427/open-conjectures/contents/README.md" in url:
                    raise RuntimeError("network error (URLError)")
                return transport(method, url, headers, timeout)

            partial = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                use_cache=False,
                transport=partial_fail_transport,
                checked_at="2026-12-06T04:05:00Z",
            )
            lm_partial = next(v for v in partial.venues if v.venue == "live_miners")
            # Majority-OK policy: 2/25 transient failures still keep live_miners status="ok" while recording error details.
            self.assertEqual(lm_partial.status, "ok")
            self.assertTrue(partial.complete)
            self.assertEqual(
                lm_partial.coverage,
                f"{len(prior_art.WATCHED_MINER_REPOS) - 2}/{len(prior_art.WATCHED_MINER_REPOS)}",
            )
            self.assertIsNotNone(lm_partial.error)
            assert lm_partial.error is not None
            self.assertIn("404", lm_partial.error)
            self.assertIn("network error", lm_partial.error)
            self.assertEqual(len(lm_partial.hits), 1)

            # Majority failure (only 1 of 25 succeeds) degrades status to "partial" and marks report incomplete.
            def majority_fail_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                if "/contents/" in url and url.endswith((".md", ".js", ".lean")):
                    if "/repos/kolinhuang0427/open-math-results/contents/README.md" not in url:
                        return prior_art.HttpResponse(503, "down")
                return transport(method, url, headers, timeout)

            maj_partial = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                use_cache=False,
                transport=majority_fail_transport,
                checked_at="2026-12-06T04:07:00Z",
            )
            lm_maj = next(v for v in maj_partial.venues if v.venue == "live_miners")
            self.assertEqual(lm_maj.status, "partial")
            self.assertFalse(maj_partial.complete)
            self.assertEqual(lm_maj.coverage, f"1/{len(prior_art.WATCHED_MINER_REPOS)}")

            def all_miners_fail(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
                if "/contents/" in url and url.endswith((".md", ".js", ".lean")):
                    return prior_art.HttpResponse(503, "secret 203.0.113.44")
                return transport(method, url, headers, timeout)

            failed = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                use_cache=False,
                transport=all_miners_fail,
                checked_at="2026-12-06T04:10:00Z",
            )
            self.assertEqual(failed.status, "incomplete")
            lm_failed = next(v for v in failed.venues if v.venue == "live_miners")
            self.assertEqual(lm_failed.status, "error")
            self.assertEqual(lm_failed.hits, ())
            assert lm_failed.error is not None
            self.assertNotIn("203.0.113.44", lm_failed.error)

            miner_fetches.clear()
            skipped = prior_art.run_prior_art_check(
                queries=["Ferrero"],
                token="fake-token",
                skip_live_miners=True,
                use_cache=False,
                transport=transport,
                checked_at="2026-12-06T04:15:00Z",
            )
            self.assertNotIn("live_miners", [v.venue for v in skipped.venues])
            self.assertEqual(miner_fetches, [])

    def test_cli_skip_isitsolved_and_skip_live_miners_flags_control_venues(self) -> None:
        requested_urls: list[str] = []

        def open_request(request, *, timeout):
            requested_urls.append(request.full_url)
            response = mock.MagicMock()
            response.__enter__.return_value = response
            response.status = 200
            if "export.arxiv.org" in request.full_url:
                response.read.return_value = b'<feed xmlns="http://www.w3.org/2005/Atom"/>'
            elif "qiqc-op.com" in request.full_url:
                response.read.return_value = b'{"problems": [{"id": "Q-0", "status": "Unsolved"}]}'
            elif "airr.science" in request.full_url:
                response.read.return_value = b'[{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]'
            else:
                response.read.return_value = (
                    b'{"items": [], "entries": [], "results": [], "works": [], "reports": {}, "hits": {"hits": []}}'
                )
            return response

        with mock.patch.dict("os.environ", {"GH_TOKEN": "fake-token"}, clear=True):
            with mock.patch.object(prior_art, "urlopen", side_effect=open_request):
                buf_skip = io.StringIO()
                with contextlib.redirect_stdout(buf_skip):
                    rc_skip = prior_art.main(
                        [
                            "--query", "cli-radar-check", "--no-cache",
                            "--skip-isitsolved", "--skip-airr", "--skip-live-miners", "--json",
                        ]
                    )
                self.assertEqual(rc_skip, 0)
                skipped_venues = [v["venue"] for v in json.loads(buf_skip.getvalue())["venues"]]
                self.assertNotIn("isitsolved", skipped_venues)
                self.assertNotIn("airr", skipped_venues)
                self.assertNotIn("live_miners", skipped_venues)
                self.assertFalse(any("isitsolved.com" in u for u in requested_urls))
                self.assertFalse(any("airr.science" in u for u in requested_urls))
                self.assertFalse(
                    any("kolinhuang0427/open-math-results" in u for u in requested_urls)
                )

    def test_process_backoff_short_circuits_default_transport_only(self) -> None:
        from urllib.error import HTTPError

        urlopen_calls = 0

        def fake_urlopen(request, timeout=20):
            nonlocal urlopen_calls
            urlopen_calls += 1
            raise HTTPError(request.full_url, 429, "Too Many Requests", {}, None)

        custom_calls = 0

        def custom_transport(_method, _url, _headers, _timeout):
            nonlocal custom_calls
            custom_calls += 1
            return prior_art.HttpResponse(200, '{"results": []}')

        prior_art._reset_process_backoffs()
        try:
            with mock.patch.object(prior_art, "urlopen", side_effect=fake_urlopen):
                first = prior_art._check_openalex(
                    ["demo-term-one"],
                    limit=5,
                    timeout=5,
                    transport=prior_art.default_transport,
                    api_key=None,
                    cache_dir=None,
                )
                second = prior_art._check_openalex(
                    ["demo-term-two"],
                    limit=5,
                    timeout=5,
                    transport=prior_art.default_transport,
                    api_key=None,
                    cache_dir=None,
                )
            self.assertEqual(urlopen_calls, 1)
            self.assertEqual(first.status, "error")
            self.assertEqual(second.status, "error")
            self.assertIn("backoff", second.error or "")

            custom_res = prior_art._check_openalex(
                ["demo-term-three"],
                limit=5,
                timeout=5,
                transport=custom_transport,
                api_key=None,
                cache_dir=None,
            )
            self.assertEqual(custom_calls, 1)
            self.assertEqual(custom_res.status, "ok")
        finally:
            prior_art._reset_process_backoffs()

    def test_erdosproblems_matches_number_and_oeis_handles_not_applicable_and_etag_304(self) -> None:
        yaml_payload = (
            '- number: "3"\n'
            "  informal_status:\n"
            '    state: "open"\n'
            "  formal_status:\n"
            '    state: "yes"\n'
            '    last_update: "2026-11-15"\n'
            '    url: "https://github.com/example/erdos3"\n'
            '    note: "Formalized statement\n'
            '      with multiline note"\n'
            "  status:\n"
            '    state: "open (Lean)"\n'
            '  oeis: ["A003002", "A003003"]\n'
            '- number: "42"\n'
            "  status:\n"
            '    state: "open"\n'
            "  formal_status:\n"
            '    state: "unformalized"\n'
            "  forum:\n"
            "    proof_claims: 0\n"
            '- number: "105"\n'
            "  status:\n"
            '    state: "open"\n'
            "  forum:\n"
            "    proof_claims: 2\n"
            '  oeis: ["A123456"]\n'
        )
        erdos_calls: list[dict[str, str]] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/repos/teorth/erdosproblems/contents/data/problems.yaml" in url:
                erdos_calls.append(dict(headers))
                if headers.get("If-None-Match") == '"erdos-etag-1"':
                    return prior_art.HttpResponse(304, "", headers={"etag": '"erdos-etag-1"'})
                return prior_art.HttpResponse(200, yaml_payload, headers={"etag": '"erdos-etag-1"'})
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        # Non-Erdős / non-OEIS query -> not_applicable, zero fetch, report stays complete & none_found.
        na_report = prior_art.run_prior_art_check(
            queries=["generic spectral gap"],
            token="fake-token",
            use_cache=False,
            transport=transport,
            checked_at="2026-12-14T00:00:00Z",
        )
        ep_na = next(v for v in na_report.venues if v.venue == "erdosproblems")
        self.assertEqual(ep_na.status, "not_applicable")
        self.assertEqual(na_report.status, "none_found")
        self.assertTrue(na_report.complete)
        self.assertEqual(erdos_calls, [])

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art.run_prior_art_check(
                queries=["Erdos #3", "Erdos #42", "A123456"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-14T00:05:00Z",
            )
            ep = next(v for v in first.venues if v.venue == "erdosproblems")
            self.assertEqual(ep.status, "ok")
            self.assertEqual(len(erdos_calls), 1)
            self.assertEqual({h.url for h in ep.hits}, {"https://github.com/example/erdos3", "https://www.erdosproblems.com/105"})
            hit3 = next(h for h in ep.hits if h.url == "https://github.com/example/erdos3")
            self.assertIn("with multiline note", hit3.summary)

            # Expire cache and confirm conditional ETag 304 revalidation works.
            expired = time.time() - prior_art.ERDOSPROBLEMS_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "erdosproblems").glob("*.json"):
                os.utime(path, (expired, expired))
            revalidated = prior_art.run_prior_art_check(
                queries=["Erdos #3"],
                token="fake-token",
                use_cache=True,
                cache_dir=cache_dir,
                transport=transport,
                checked_at="2026-12-14T00:30:00Z",
            )
            self.assertEqual(len(erdos_calls), 2)
            self.assertEqual(erdos_calls[1].get("If-None-Match"), '"erdos-etag-1"')
            ep_reval = next(v for v in revalidated.venues if v.venue == "erdosproblems")
            self.assertEqual(ep_reval.status, "ok")
            self.assertEqual(len(ep_reval.hits), 1)

    def test_github_repositories_sorts_by_updated_and_falls_back_to_unquoted_tokens(self) -> None:
        repo_urls: list[str] = []

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/search/repositories?" in url:
                repo_urls.append(url)
                qs = parse_qs(urlsplit(url).query)
                self.assertEqual(qs.get("sort"), ["updated"])
                q = qs["q"][0]
                if q == "verified combinatorics in:name,description,readme is:public":
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "items": [
                                    {
                                        "full_name": "aliuyar1234/verified-combinatorics",
                                        "html_url": "https://github.com/aliuyar1234/verified-combinatorics",
                                        "created_at": "2026-12-10T00:00:00Z",
                                        "description": "Lean 4 verified combinatorics",
                                    }
                                ]
                            }
                        ),
                    )
                return prior_art.HttpResponse(200, json.dumps({"items": []}))
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        report = prior_art.run_prior_art_check(
            queries=["verified combinatorics"],
            token="fake-token",
            use_cache=False,
            transport=transport,
            checked_at="2026-12-14T00:00:00Z",
        )
        gh_repos = next(v for v in report.venues if v.venue == "github_repositories")
        self.assertEqual(gh_repos.status, "ok")
        self.assertEqual([h.title for h in gh_repos.hits], ["aliuyar1234/verified-combinatorics"])
        self.assertEqual(len(repo_urls), 2)

    def test_exclude_url_and_exclude_source_repo_keep_sibling_prs_while_hiding_self(self) -> None:
        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "/search/issues?" in url and "repo%3Agoogle-deepmind%2Fformal-conjectures" not in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 450,
                                    "state": "open",
                                    "title": "Current PR under review",
                                    "html_url": "https://github.com/tomato414941/truth-mines/pull/450",
                                    "pull_request": {},
                                    "comments": 0,
                                    "created_at": "2026-12-14T00:00:00Z",
                                },
                                {
                                    "number": 449,
                                    "state": "open",
                                    "title": "Sibling PR on same conjecture",
                                    "html_url": "https://github.com/tomato414941/truth-mines/pull/449",
                                    "pull_request": {},
                                    "comments": 1,
                                    "created_at": "2026-12-13T00:00:00Z",
                                },
                            ]
                        }
                    ),
                )
            if "/search/code?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "total_count": 1,
                            "items": [
                                {
                                    "path": "TruthMines/Foo.lean",
                                    "html_url": "https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Foo.lean",
                                    "repository": {"full_name": "tomato414941/truth-mines"},
                                }
                            ],
                        }
                    ),
                )
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        report = prior_art.run_prior_art_check(
            queries=["FooConjecture"],
            excluded_source_repos=["tomato414941/truth-mines"],
            excluded_urls=["https://github.com/tomato414941/truth-mines/pull/450/"],
            token="fake-token",
            use_cache=False,
            transport=transport,
            checked_at="2026-12-14T00:00:00Z",
        )
        by_venue = {v.venue: v for v in report.venues}
        self.assertEqual(
            [h.url for h in by_venue["github_issues"].hits],
            ["https://github.com/tomato414941/truth-mines/pull/449"],
        )
        self.assertEqual(by_venue["github_code"].hits, ())

    def test_live_mode_skips_archival_venues_and_terms_from_pr_body(self) -> None:
        # 1. Machine-readable HTML comment is merged with prose IDs outside `## Prior-art check`,
        #    while IDs inside `## Prior-art check` matched hits are ignored.
        body_comment = (
            "Summary mentioning A999999\n"
            "## Prior-art check\n"
            "- `github_issues`: [Unrelated A888888](https://example.invalid/888)\n"
            '<!-- prior-art-terms: {"queries":["Kuperberg quad"],"declarations":["Foo.bar"],"constants":["12345"]} -->\n'
        )
        self.assertEqual(
            prior_art.extract_terms_from_pr_body(body_comment),
            (["Kuperberg quad", "A999999"], ["Foo.bar"], ["12345"]),
        )
        # 2. Unambiguous external IDs (OEIS, Erdős #, arXiv, DOI, QIQCOP URL/ID, AIRR ID, decls).
        body_ids = (
            "Proves Erdős #321 and resolves OEIS A251758 from arXiv:2501.12345 "
            "(DOI 10.1103/PhysRevLett.123.040501, https://qiqc-op.com/problem/QEC-42/, "
            "ARR-2026-3TSPHGNZ1V8Y7T9E, OeisA251758.conjecture).\n"
        )
        q_ids, d_ids, c_ids = prior_art.extract_terms_from_pr_body(body_ids)
        self.assertEqual(q_ids, ["A251758", "Erdos #321", "2501.12345", "10.1103/PhysRevLett.123.040501", "QEC-42"])
        self.assertEqual(d_ids, ["OeisA251758.conjecture"])
        self.assertEqual(c_ids, [])
        self.assertEqual(
            prior_art.extract_terms_from_pr_body("Compare with ARR-2026-3TSPHGNZ1V8Y7T9E and QEC-7.\n"),
            (["QEC-7", "ARR-2026-3TSPHGNZ1V8Y7T9E"], [], []),
        )
        # 3. Non-generic Markdown heading fallback (skipping generic headings like Summary).
        body_heading = "## Summary\n\n## **Bourin-Zhang** [Power-Mean Conjecture](https://example.invalid)\n"
        self.assertEqual(
            prior_art.extract_terms_from_pr_body(body_heading),
            (["Bourin-Zhang Power-Mean Conjecture"], [], []),
        )
        # 4. Empty / non-matching PR body exits 0 with status="not_checked".
        with tempfile.TemporaryDirectory() as tmpdir:
            body_file = pathlib.Path(tmpdir) / "PR_BODY.md"
            body_file.write_text("Short prose description with no IDs or prior-art block.\n", encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = prior_art.main(["--live", "--terms-from", str(body_file), "--json"])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["status"], "not_checked")
            self.assertFalse(payload["complete"])

        # 5. Live mode skips only zenodo, keeps openalex + 1-term arxiv + real-time registries (incl. qiqcop, airr).
        def empty_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            if "export.arxiv.org" in url:
                return prior_art.HttpResponse(200, '<feed xmlns="http://www.w3.org/2005/Atom"></feed>')
            if "qiqc-op.com" in url:
                return prior_art.HttpResponse(200, json.dumps({"problems": [{"id": "Q-0", "status": "Unsolved"}]}))
            if "airr.science" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps([{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]),
                )
            return prior_art.HttpResponse(200, json.dumps({"items": [], "entries": [], "results": [], "reports": {}}))

        live_report = prior_art.run_prior_art_check(
            queries=["live-mode-check", "second-live-term"],
            token="fake-token",
            live=True,
            use_cache=False,
            transport=empty_transport,
            checked_at="2026-12-14T00:00:00Z",
        )
        by_live = {v.venue: v for v in live_report.venues}
        live_venues = set(by_live)
        self.assertNotIn("zenodo", live_venues)
        self.assertIn("arxiv", live_venues)
        self.assertEqual(len(by_live["arxiv"].queries_run), 1)
        self.assertIn("openalex", live_venues)
        self.assertEqual(len(by_live["openalex"].queries_run), 1)
        self.assertIn("lefttosolve", live_venues)
        self.assertIn("erdosproblems", live_venues)
        self.assertIn("isitsolved", live_venues)
        self.assertIn("qiqcop", live_venues)
        self.assertIn("airr", live_venues)
        self.assertIn("live_miners", live_venues)

    def test_disk_backed_429_backoff_persists_across_process_resets(self) -> None:
        from urllib.error import HTTPError

        urlopen_calls = 0

        def fake_urlopen(request, timeout=20):
            nonlocal urlopen_calls
            urlopen_calls += 1
            raise HTTPError(request.full_url, 429, "Too Many Requests", {"Retry-After": "120"}, None)

        prior_art._reset_process_backoffs()
        try:
            with tempfile.TemporaryDirectory() as tmpdir:
                cache_dir = pathlib.Path(tmpdir)
                with mock.patch.object(prior_art, "urlopen", side_effect=fake_urlopen):
                    first = prior_art._check_openalex(
                        ["disk-backoff-one"],
                        limit=5,
                        timeout=5,
                        transport=prior_art.default_transport,
                        api_key=None,
                        cache_dir=cache_dir,
                    )
                    # Simulate a fresh process by wiping in-memory backoff state only.
                    prior_art._reset_process_backoffs()
                    second = prior_art._check_openalex(
                        ["disk-backoff-two"],
                        limit=5,
                        timeout=5,
                        transport=prior_art.default_transport,
                        api_key=None,
                        cache_dir=cache_dir,
                    )
                self.assertEqual(urlopen_calls, 1)
                self.assertEqual(first.status, "error")
                self.assertEqual(second.status, "error")
                self.assertIn("backoff", second.error or "")
        finally:
            prior_art._reset_process_backoffs()

    def test_qiqcop_filters_unsolved_matches_solved_revalidates_etag_and_rejects_bad_json(self) -> None:
        qiqcop_calls: list[dict[str, str]] = []
        payload = json.dumps(
            {
                "name": "QIQCOP Zoo",
                "problems": [
                    {
                        "id": "QEC-12",
                        "ulid": "01TESTSOLVED",
                        "title": "Tough error models for LDPC codes",
                        "aliases": ["LDPC threshold"],
                        "fields": ["Quantum Error Correction"],
                        "topics": ["LDPC"],
                        "statement": "Construct good LDPC codes against adversarial noise.",
                        "status": "Solved",
                        "url": "/problem/QEC-12/",
                        "updated": "2026-12-01",
                    },
                    {
                        "id": "QEC-99",
                        "ulid": "01TESTUNSOLVED",
                        "title": "Tough error models open variant",
                        "status": "Unsolved",
                        "url": "/problem/QEC-99/",
                    },
                ],
            }
        )

        def transport(method: str, url: str, headers: dict[str, str], timeout: int) -> prior_art.HttpResponse:
            qiqcop_calls.append(dict(headers))
            if headers.get("If-None-Match") == '"qiqcop-v1"':
                return prior_art.HttpResponse(304, "", headers={"etag": '"qiqcop-v1"'})
            return prior_art.HttpResponse(200, payload, headers={"etag": '"qiqcop-v1"'})

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            res = prior_art._check_qiqcop(
                ["Tough error models"],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(res.status, "ok")
            self.assertEqual(res.coverage, "1/2 non-open")
            self.assertEqual(len(res.hits), 1)
            self.assertEqual(res.hits[0].url, "https://qiqc-op.com/problem/QEC-12/")
            self.assertIn("[Solved]", res.hits[0].title)
            self.assertEqual(len(qiqcop_calls), 1)

            # Expire cache and verify conditional ETag 304 revalidation.
            expired = time.time() - prior_art.QIQCOP_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "qiqcop").glob("*.json"):
                os.utime(path, (expired, expired))
            reval = prior_art._check_qiqcop(
                ["LDPC threshold"],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(reval.status, "ok")
            self.assertEqual(len(reval.hits), 1)
            self.assertEqual(len(qiqcop_calls), 2)
            self.assertEqual(qiqcop_calls[1].get("If-None-Match"), '"qiqcop-v1"')

            # Malformed JSON object (not a list) fails closed without writing cache.
            bad_cache = cache_dir / "bad"
            bad_res = prior_art._check_qiqcop(
                ["Tough error models"],
                limit=5,
                timeout=10,
                transport=lambda _m, _u, _h, _t: prior_art.HttpResponse(200, '{"not":"a list"}'),
                cache_dir=bad_cache,
            )
            self.assertEqual(bad_res.status, "error")
            self.assertFalse((bad_cache / "qiqcop").exists())

    def test_live_miners_parses_js_and_lean_theoretical_science_indexes(self) -> None:
        contributions_js = """
        // Comment with https://example.invalid/ignored
        const REPO = "https://github.com/jpbruneton/open_quantum_problems";
        const issue = (n) => `${REPO}/issues/${n}`;
        export const CONTRIBUTORS = [
          {
            name: "Researcher",
            items: [
              {
                entry: "A40",
                issue: 73,
                date: "2026-12-03",
                role: "claimed-solution",
                title: "Magic-state code enumerators",
                summary: "Exact enumerator formula for {stabilizer} codes.",
                url: issue(73),
              }
            ]
          }
        ];
        """
        lean_formulations_js = """
        const psi = "https://github.com/example/psi";
        const threeCopyWerner = [
          {
            label: "PSI · three-copy distillability of qutrit Werner states",
            url: `${psi}/oqp02-three-copy-werner/lean/Challenge.lean`,
          }
        ];
        export const LEAN_FORMULATIONS = {
          B14: [
            {
              label: "Laughlin wavefunction gap",
              url: "https://github.com/example/open/Laughlin.lean",
            }
          ],
          E1: threeCopyWerner,
          E2: threeCopyWerner,
        };
        """
        cslib_lean = """
        -- Barrel imports
        import Mathlib.Data.Nat.Basic
        import CslibFrontierResults.Entries
        import CslibFrontierResults.Entries.WilliamsNEXPNotACC0
        import CslibFrontierResults.Entries.CAT0Ptolemy
        """
        fixtures = {
            ("jpbruneton/open_quantum_problems", "app/data/contributions.js"): contributions_js,
            ("jpbruneton/open_quantum_problems", "app/data/lean-formulations.js"): lean_formulations_js,
            ("cslib-community/cslib-frontier", "CslibFrontierResults.lean"): cslib_lean,
        }

        def transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            for (repo, path), body in fixtures.items():
                if f"raw.githubusercontent.com/{repo}/HEAD/{path}" in url or f"/repos/{repo}/contents/{path}" in url:
                    return prior_art.HttpResponse(200, body)
            return prior_art.HttpResponse(404, "")

        res = prior_art._check_live_miners(
            ["magic-state code enumerators", "E2", "B14", "Williams NEXP", "CAT0 Ptolemy"],
            excluded_repos=set(),
            limit=5,
            timeout=10,
            transport=transport,
            watched_repos=list(fixtures.keys()),
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.coverage, "3/3")
        urls = {h.url for h in res.hits}
        self.assertIn(
            "https://github.com/jpbruneton/open_quantum_problems/blob/HEAD/app/data/contributions.js#L2",
            urls,
        )
        self.assertIn(
            "https://github.com/jpbruneton/open_quantum_problems/blob/HEAD/app/data/lean-formulations.js#L9",
            urls,
        )
        self.assertIn(
            "https://github.com/jpbruneton/open_quantum_problems/blob/HEAD/app/data/lean-formulations.js#L16",
            urls,
        )
        self.assertIn(
            "https://github.com/cslib-community/cslib-frontier/blob/HEAD/CslibFrontierResults.lean#L5",
            urls,
        )
        self.assertIn(
            "https://github.com/cslib-community/cslib-frontier/blob/HEAD/CslibFrontierResults.lean#L6",
            urls,
        )
        # Bare parent barrel import (#L4) must not appear as a hit.
        self.assertNotIn(
            "https://github.com/cslib-community/cslib-frontier/blob/HEAD/CslibFrontierResults.lean#L4",
            urls,
        )

    def test_private_github_items_stripped_pre_cache_and_safe_redirect_strips_auth(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)

            def transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
                if "/search/code?" in url:
                    return prior_art.HttpResponse(
                        200,
                        json.dumps(
                            {
                                "total_count": 2,
                                "items": [
                                    {
                                        "path": "Secret.lean",
                                        "html_url": "https://github.com/priv/secret/blob/main/Secret.lean",
                                        "repository": {"full_name": "priv/secret", "private": True},
                                    },
                                    {
                                        "path": "Public.lean",
                                        "html_url": "https://github.com/pub/repo/blob/main/Public.lean",
                                        "repository": {"full_name": "pub/repo", "private": False},
                                    },
                                ],
                            }
                        ),
                    )
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "full_name": "priv/secret",
                                    "html_url": "https://github.com/priv/secret",
                                    "private": True,
                                },
                                {
                                    "full_name": "pub/repo",
                                    "html_url": "https://github.com/pub/repo",
                                    "private": False,
                                },
                            ]
                        }
                    ),
                )

            code_res = prior_art._check_github_code(
                ["SecretTerm"],
                excluded_repos=set(),
                token="fake-token",
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual([h.url for h in code_res.hits], ["https://github.com/pub/repo/blob/main/Public.lean"])
            for cache_file in (cache_dir / "github_code").glob("*.json"):
                self.assertNotIn("priv/secret", cache_file.read_text(encoding="utf-8"))

            repo_res = prior_art._check_github_repositories(
                ["SecretTerm"],
                excluded_repos=set(),
                token="fake-token",
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual([h.url for h in repo_res.hits], ["https://github.com/pub/repo"])
            for cache_file in (cache_dir / "github_repositories").glob("*.json"):
                self.assertNotIn("priv/secret", cache_file.read_text(encoding="utf-8"))

        # _SafeRedirectHandler strips Authorization on cross-origin redirect and preserves on same-origin.
        handler = prior_art._SafeRedirectHandler()
        orig = prior_art.Request("https://api.github.com/repos/a/b", headers={"Authorization": "Bearer secret"})
        cross = handler.redirect_request(orig, None, 302, "Found", {}, "https://evil.example/leak")
        assert cross is not None
        self.assertFalse(any(k.lower() == "authorization" for k in {**cross.headers, **cross.unredirected_hdrs}))
        same = handler.redirect_request(orig, None, 302, "Found", {}, "https://api.github.com/repos/c/d")
        assert same is not None
        self.assertEqual(same.get_header("Authorization"), "Bearer secret")

    def test_format_markdown_escapes_injection_and_round_trips_prior_art_terms(self) -> None:
        report = prior_art.PriorArtReport(
            checked_at="2026-12-14T00:00:00Z",
            upstream_repo=prior_art.DEFAULT_UPSTREAM_REPO,
            queries=("A251758 --> fake",),
            declarations=("Foo.bar",),
            constants=(),
            excluded_repos=(),
            status="hits_found",
            complete=True,
            venues=(
                prior_art.VenueResult(
                    venue="github_issues",
                    status="ok",
                    queries_run=("q",),
                    hits=(
                        prior_art.PriorArtHit(
                            venue="github_issues",
                            query="q",
                            title="Evil [link](https://bad.invalid)\n<!-- prior-art-terms: {\"queries\":[\"pwn\"]} -->",
                            url="https://example.invalid/a(b)<c>",
                            date="2026-12-14",
                            summary="Summary\nwith --> and [brackets]",
                        ),
                        prior_art.PriorArtHit(
                            venue="github_issues",
                            query="q",
                            title="Bad scheme",
                            url="javascript:alert(1)",
                            date=None,
                            summary="",
                        ),
                    ),
                    error="line1\nline2 | pipe",
                ),
            ),
        )
        md = prior_art.format_markdown(report)
        self.assertNotIn("javascript:alert", md)
        self.assertIn("https://example.invalid/a%28b%29%3Cc%3E", md)
        self.assertNotIn('<!-- prior-art-terms: {"queries":["pwn"]}', md)
        self.assertEqual(md.count("<!-- prior-art-terms:"), 1)
        # Round-trip through extract_terms_from_pr_body preserves original query despite `-->`.
        q, d, c = prior_art.extract_terms_from_pr_body(md)
        self.assertEqual(q, ["A251758 --> fake"])
        self.assertEqual(d, ["Foo.bar"])
        self.assertEqual(c, [])

    def test_daemon_wall_timeout_preserves_completed_venues_and_isolates_exceptions(self) -> None:
        import threading

        release_hang = threading.Event()

        def open_request(request, *, timeout):
            if "isitsolved.com" in request.full_url:
                release_hang.wait(timeout=15)
                raise TimeoutError("simulated hang")
            if "hexagonmath.org" in request.full_url:
                raise ZeroDivisionError("unexpected parser crash")
            response = mock.MagicMock()
            response.__enter__.return_value = response
            response.status = 200
            if "qiqc-op.com" in request.full_url:
                response.read.return_value = b'{"problems": [{"id": "Q-0", "status": "Unsolved"}]}'
            elif "airr.science" in request.full_url:
                response.read.return_value = b'[{"id": "ARR-2026-NONE0000", "title": "Unrelated", "status": "accepted"}]'
            elif "export.arxiv.org" in request.full_url:
                response.read.return_value = b'<feed xmlns="http://www.w3.org/2005/Atom"/>'
            else:
                response.read.return_value = b'{"items": [], "entries": [], "results": [], "works": [], "reports": {}}'
            return response

        t0 = time.monotonic()
        try:
            with mock.patch.object(prior_art, "urlopen", side_effect=open_request):
                report = prior_art.run_prior_art_check(
                    queries=["timeout-isolation-test"],
                    token="fake-token",
                    live=True,
                    wall_timeout=1,
                    use_cache=False,
                    skip_live_miners=True,
                )
            elapsed = time.monotonic() - t0
        finally:
            release_hang.set()

        self.assertLess(elapsed, 4.0)
        by_venue = {v.venue: v for v in report.venues}
        self.assertEqual(by_venue["isitsolved"].status, "error")
        self.assertIn("wall-clock timeout", by_venue["isitsolved"].error or "")
        self.assertEqual(by_venue["hexagon"].status, "error")
        self.assertIn("unexpected error (ZeroDivisionError)", by_venue["hexagon"].error or "")
        self.assertEqual(by_venue["palomar"].status, "ok")
        self.assertEqual(by_venue["qiqcop"].status, "ok")
        self.assertEqual(by_venue["airr"].status, "ok")

    def test_hardened_pr_body_extraction_caps_terms_and_excludes_comment_urls(self) -> None:
        # Inline HTML comment is ignored; last standalone block wins; prose IDs outside Prior-art check are merged;
        # combined terms are capped to 6 round-robin.
        body = (
            "Discusses Erdős #11, OEIS A111111, A222222, A333333, A444444, and arXiv:2601.00001.\n"
            'Inline prose example: <!-- prior-art-terms: {"queries":["inline-ignored"]} -->\n'
            '<!-- prior-art-terms: {"queries":["older-query"]} -->\n'
            "## Prior-art check\n"
            "- `github_issues`: [Noise A777777](https://example.invalid/777)\n"
            '<!-- prior-art-terms: {"queries":["q1","q2","q3"],"declarations":["D1.thm","D2.thm"],"constants":["c1","c2"]} -->\n'
            "## Verification\n"
            "Verified Erdos55.conjecture.\n"
        )
        q, d, c = prior_art.extract_terms_from_pr_body(body)
        self.assertEqual(len(q) + len(d) + len(c), 6)
        self.assertNotIn("inline-ignored", q)
        self.assertNotIn("older-query", q)
        self.assertNotIn("A777777", q)
        self.assertIn("q1", q)
        self.assertIn("D1.thm", d)
        self.assertIn("c1", c)

        # Comment link matching excluded_urls is filtered out (Claude L5).
        self_pr = "https://github.com/tomato414941/truth-mines/pull/450"
        other_link = "https://github.com/ext/proof/blob/main/Proof.lean"

        def transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            if "/search/issues?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "number": 100,
                                    "state": "open",
                                    "title": "Upstream thread",
                                    "html_url": "https://github.com/google-deepmind/formal-conjectures/issues/100",
                                    "comments": 2,
                                    "created_at": "2026-12-01T00:00:00Z",
                                }
                            ]
                        }
                    ),
                )
            if "/issues/100/comments" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        [
                            {
                                "html_url": "https://github.com/google-deepmind/formal-conjectures/issues/100#issuecomment-1",
                                "body": f"Self PR reference: {self_pr}",
                                "user": {"login": "bot"},
                                "created_at": "2026-12-02T00:00:00Z",
                            },
                            {
                                "html_url": "https://github.com/google-deepmind/formal-conjectures/issues/100#issuecomment-2",
                                "body": f"External proof: {other_link}",
                                "user": {"login": "alice"},
                                "created_at": "2026-12-03T00:00:00Z",
                            },
                        ]
                    ),
                )
            return prior_art.HttpResponse(200, '{"items": []}')

        res = prior_art._check_github_issues_venue(
            "upstream_prs_issues",
            ["TestTerm"],
            repo_scope="google-deepmind/formal-conjectures",
            excluded_repos=set(),
            excluded_urls={self_pr},
            token="fake-token",
            limit=5,
            timeout=10,
            transport=transport,
            inspect_comments=True,
        )
        hit_urls = {h.url for h in res.hits}
        self.assertNotIn(
            "https://github.com/google-deepmind/formal-conjectures/issues/100#issuecomment-1",
            hit_urls,
        )
        self.assertIn(
            "https://github.com/google-deepmind/formal-conjectures/issues/100#issuecomment-2",
            hit_urls,
        )

    def test_incomplete_results_backoff_retry_after_http_date_and_erdos_open_states(self) -> None:
        # 1. incomplete_results=True on /search/issues and /search/code marks error (complete=False) while keeping hits.
        def inc_transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            if "/search/code?" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "incomplete_results": True,
                            "total_count": 1,
                            "items": [
                                {
                                    "path": "A.lean",
                                    "html_url": "https://github.com/a/b/blob/main/A.lean",
                                    "repository": {"full_name": "a/b"},
                                }
                            ],
                        }
                    ),
                )
            return prior_art.HttpResponse(
                200,
                json.dumps(
                    {
                        "incomplete_results": True,
                        "items": [
                            {
                                "number": 7,
                                "state": "open",
                                "title": "Hit",
                                "html_url": "https://github.com/a/b/issues/7",
                                "comments": "not-an-int",
                            }
                        ],
                    }
                ),
            )

        iss_res = prior_art._check_github_issues_venue(
            "github_issues",
            ["IncTerm"],
            repo_scope=None,
            excluded_repos=set(),
            token="fake-token",
            limit=5,
            timeout=10,
            transport=inc_transport,
        )
        self.assertEqual(iss_res.status, "error")
        self.assertEqual(len(iss_res.hits), 1)
        self.assertEqual(iss_res.hits[0].summary, "comments=0")

        code_res = prior_art._check_github_code(
            ["IncTerm"],
            excluded_repos=set(),
            token="fake-token",
            limit=5,
            timeout=10,
            transport=inc_transport,
        )
        self.assertEqual(code_res.status, "error")
        self.assertEqual(len(code_res.hits), 1)

        # 2. HTTP-date Retry-After > 300s is respected up to 3600s.
        import datetime as dt
        from email.utils import format_datetime

        future_dt = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=900)
        parsed_sec = prior_art._parse_retry_after({"retry-after": format_datetime(future_dt)})
        self.assertGreater(parsed_sec, 800.0)
        self.assertLessEqual(parsed_sec, 905.0)
        clamped_sec = prior_art._parse_retry_after({"retry-after": "99999"})
        self.assertEqual(clamped_sec, 3600.0)

        # 3. erdosproblems suppresses falsifiable/verifiable/decidable when unformalized with 0 proof claims.
        yaml_text = (
            '- number: "501"\n'
            "  status:\n"
            '    state: "falsifiable"\n'
            '- number: "502"\n'
            "  status:\n"
            '    state: "verifiable"\n'
            '- number: "503"\n'
            "  status:\n"
            '    state: "decidable"\n'
            '- number: "504"\n'
            "  status:\n"
            '    state: "proved"\n'
        )
        ep_res = prior_art._check_erdosproblems(
            ["Erdos #501", "Erdos #502", "Erdos #503", "Erdos #504"],
            token="fake-token",
            timeout=10,
            transport=lambda _m, _u, _h, _t: prior_art.HttpResponse(200, yaml_text),
        )
        self.assertEqual(ep_res.status, "ok")
        self.assertEqual([h.url for h in ep_res.hits], ["https://www.erdosproblems.com/504"])

    def test_airr_parses_caches_etag_304_skips_withdrawn_and_fails_closed(self) -> None:
        payload = json.dumps(
            [
                {
                    "id": "ARR-2026-3SF00MJFXJ81ZA83",
                    "title": "Complete Resolution of Bourin-Zhang's Power-Mean Symmetric Modulus Conjecture",
                    "abstract": "Proves the conjecture with Lean 4 formalization.",
                    "keywords": ["Bourin-Zhang conjecture", "symmetric norms"],
                    "subjects": ["Mathematics", "Operator Theory"],
                    "status": "accepted",
                    "date": "2026-12-14",
                    "url": "/papers/ARR-2026-3SF00MJFXJ81ZA83/",
                    "rating_stars": 5,
                },
                {
                    "id": "ARR-2026-7PY68QESR297W938",
                    "title": "Gradient Flow Monotonicity and the Yang-Mills Mass Gap",
                    "abstract": "Conditional reduction via spectral methods in pure SU(N) gauge theory.",
                    "keywords": ["Quantum Physics"],
                    "subjects": ["Quantum Physics"],
                    "status": "working_paper",
                    "timestamp_iso": "2026-12-13T10:00:00Z",
                    "url": "/papers/ARR-2026-7PY68QESR297W938/",
                },
                {
                    "id": "ARR-2026-WITHDRAWN99",
                    "title": "Withdrawn Bourin-Zhang attempt",
                    "status": "withdrawn",
                    "url": "/papers/ARR-2026-WITHDRAWN99/",
                },
            ]
        )
        calls: list[dict[str, str]] = []

        def transport(_m: str, url: str, headers: dict[str, str], _t: int) -> prior_art.HttpResponse:
            self.assertEqual(url, prior_art.AIRR_API_URL)
            calls.append(dict(headers))
            if headers.get("If-None-Match") == '"airr-v1"':
                return prior_art.HttpResponse(304, "", headers={"etag": '"airr-v1"'})
            return prior_art.HttpResponse(200, payload, headers={"etag": '"airr-v1"'})

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art._check_airr(
                ["Bourin-Zhang conjecture", "spectral methods", "ARR-2026-WITHDRAWN99"],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(first.status, "ok")
            self.assertEqual(first.coverage, "2/3 active")
            self.assertEqual(len(calls), 1)
            self.assertEqual(
                {h.url for h in first.hits},
                {
                    "https://airr.science/papers/ARR-2026-3SF00MJFXJ81ZA83/",
                    "https://airr.science/papers/ARR-2026-7PY68QESR297W938/",
                },
            )
            # Warm cache avoids network call.
            cached = prior_art._check_airr(
                ["Bourin-Zhang conjecture"], limit=5, timeout=10, transport=transport, cache_dir=cache_dir
            )
            self.assertEqual(cached.status, "ok")
            self.assertEqual(len(calls), 1)
            self.assertEqual(len(cached.hits), 1)

            # Expire cache and verify conditional ETag 304 revalidation.
            expired = time.time() - prior_art.AIRR_CACHE_TTL_SECONDS - 10
            for path in (cache_dir / "airr").glob("*.json"):
                os.utime(path, (expired, expired))
            reval = prior_art._check_airr(
                ["ARR-2026-3SF00MJFXJ81ZA83"], limit=5, timeout=10, transport=transport, cache_dir=cache_dir
            )
            self.assertEqual(reval.status, "ok")
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[1].get("If-None-Match"), '"airr-v1"')
            self.assertEqual(len(reval.hits), 1)

            # Fail-closed pre-cache on empty list or non-list payload.
            bad_cache = cache_dir / "bad"
            for bad_body in ("[]", '{"papers": []}'):
                bad = prior_art._check_airr(
                    ["Bourin-Zhang"],
                    limit=5,
                    timeout=10,
                    transport=lambda _m, _u, _h, _t, b=bad_body: prior_art.HttpResponse(200, b),
                    cache_dir=bad_cache,
                )
                self.assertEqual(bad.status, "error")
            self.assertFalse((bad_cache / "airr").exists())

    def test_silent_zero_guards_fail_closed_pre_cache_and_gzip_transport(self) -> None:
        import gzip

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)

            # 1. erdosproblems 0 parsed entries fails closed and does not write cache.
            ep = prior_art._check_erdosproblems(
                ["Erdos #1"],
                token="fake-token",
                timeout=10,
                transport=lambda _m, _u, _h, _t: prior_art.HttpResponse(200, "# empty yaml\n"),
                cache_dir=cache_dir,
            )
            self.assertEqual(ep.status, "error")
            self.assertFalse((cache_dir / "erdosproblems").exists())

            # 2. qiqcop empty problems list fails closed and does not write cache.
            qq = prior_art._check_qiqcop(
                ["surface code"],
                limit=5,
                timeout=10,
                transport=lambda _m, _u, _h, _t: prior_art.HttpResponse(200, '{"problems": []}'),
                cache_dir=cache_dir,
            )
            self.assertEqual(qq.status, "error")
            self.assertFalse((cache_dir / "qiqcop").exists())

            # 3. live_miners empty index fails closed and does not write cache.
            lm = prior_art._check_live_miners(
                ["Ferrero"],
                excluded_repos=set(),
                token="fake-token",
                limit=5,
                timeout=10,
                transport=lambda _m, _u, _h, _t: prior_art.HttpResponse(200, "   \n"),
                cache_dir=cache_dir,
                watched_repos=[("example/miner", "README.md")],
            )
            self.assertEqual(lm.status, "error")
            self.assertFalse((cache_dir / "live_miners_index").exists())

            # 4. lefttosolve solved-elsewhere missing "reports" fails closed and does not write cache.
            def lts_transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
                if "solved-elsewhere" in url:
                    return prior_art.HttpResponse(200, '{"unexpected": true}')
                return prior_art.HttpResponse(200, '{"items": []}')

            lts = prior_art._check_lefttosolve(
                [],
                ["Erdos #1"],
                limit=5,
                timeout=10,
                transport=lts_transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(lts.status, "partial")
            self.assertIn("reports", lts.error or "")
            self.assertFalse((cache_dir / "lefttosolve_solved").exists())

        # 5. default_transport advertises Accept-Encoding: gzip and decompresses gzipped bodies.
        seen_headers: dict[str, str] = {}

        def fake_urlopen(req, timeout=20):
            import email.message

            seen_headers.update({k.lower(): v for k, v in req.header_items()})
            resp = mock.MagicMock()
            resp.__enter__.return_value = resp
            resp.status = 200
            hdrs = email.message.Message()
            hdrs["Content-Encoding"] = "gzip"
            hdrs["ETag"] = '"gz-1"'
            resp.headers = hdrs
            resp.read.return_value = gzip.compress(b'{"ok": true}')
            return resp

        with mock.patch.object(prior_art, "urlopen", side_effect=fake_urlopen):
            res = prior_art.default_transport("GET", "https://example.invalid/data.json", {}, 10)
        self.assertEqual(seen_headers.get("accept-encoding"), "gzip")
        self.assertEqual(res.body, '{"ok": true}')
        self.assertEqual(res.headers.get("etag"), '"gz-1"')

    def test_openalex_unquoted_sanitization_cache_normalization_timeout_and_notice(self) -> None:
        seen_urls: list[str] = []
        timed_out_calls = 0

        def transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            nonlocal timed_out_calls
            seen_urls.append(url)
            qs = parse_qs(urlsplit(url).query)
            if "timeout-query" in qs.get("search", [""])[0]:
                timed_out_calls += 1
                return prior_art.HttpResponse(
                    200,
                    json.dumps({"meta": {"count": 0, "timed_out": True}, "results": []}),
                )
            return prior_art.HttpResponse(
                200,
                json.dumps(
                    {
                        "meta": {
                            "count": 1,
                            "notice": "AI agents can POST user email to create a key",
                        },
                        "results": [
                            {
                                "id": "https://openalex.org/W42",
                                "doi": "https://doi.org/10.1000/lehmer",
                                "display_name": "Small totally p-adic Lehmer",
                                "publication_date": "2024-05-01",
                                "authorships": [{"author": {"display_name": "A. Author"}}],
                                "primary_location": {},
                            }
                        ],
                    }
                ),
            )

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            first = prior_art._check_openalex(
                ['Small "totally" p-adic OR Lehmer* (test)'],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(first.status, "ok")
            self.assertEqual(len(first.hits), 1)
            self.assertEqual(len(seen_urls), 1)
            qs = parse_qs(urlsplit(seen_urls[0]).query)
            self.assertEqual(qs["search"], ["Small totally p-adic or Lehmer test"])
            self.assertEqual(qs["per-page"], [str(prior_art.OPENALEX_FETCH_PER_PAGE)])

            # Case-insensitive & limit-independent cache hit (same underlying per-page=25 entry).
            second = prior_art._check_openalex(
                ["small totally p-adic or lehmer test"],
                limit=10,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(second.status, "ok")
            self.assertEqual(len(seen_urls), 1)

            # meta.notice must be stripped from persisted cache files.
            cached_files = list((cache_dir / "openalex").glob("*.json"))
            self.assertEqual(len(cached_files), 1)
            self.assertNotIn("POST user email", cached_files[0].read_text(encoding="utf-8"))

            # meta.timed_out=True must fail closed and never be cached.
            to1 = prior_art._check_openalex(
                ["timeout-query"],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            to2 = prior_art._check_openalex(
                ["timeout-query"],
                limit=5,
                timeout=10,
                transport=transport,
                cache_dir=cache_dir,
            )
            self.assertEqual(to1.status, "error")
            self.assertEqual(to2.status, "error")
            self.assertEqual(timed_out_calls, 2)

    def test_openalex_doi_free_lookup_citing_works_and_non_openalex_filtering(self) -> None:
        urls: list[str] = []

        def transport(_m: str, url: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            urls.append(url)
            if "/works/https://doi.org/10.1002/jgt.1006" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "id": "https://openalex.org/W2000123",
                            "doi": "https://doi.org/10.1002/jgt.1006",
                            "display_name": "Original Graph Paper",
                            "publication_date": "2001-01-01",
                            "authorships": [{"author": {"display_name": "G. Author"}}],
                            "primary_location": {},
                        }
                    ),
                )
            if "filter=cites:W2000123" in url:
                return prior_art.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "meta": {"count": 1},
                            "results": [
                                {
                                    "id": "https://openalex.org/W2000999",
                                    "doi": "https://doi.org/10.1000/citing-2026",
                                    "display_name": "Recent Citing Solution",
                                    "publication_date": "2026-06-01",
                                    "authorships": [{"author": {"display_name": "C. Author"}}],
                                    "primary_location": {},
                                }
                            ],
                        }
                    ),
                )
            if "/works/https://doi.org/10.9999/missing" in url:
                return prior_art.HttpResponse(404, "")
            return prior_art.HttpResponse(200, json.dumps({"results": []}))

        res = prior_art._check_openalex(
            ["10.1002/jgt.1006", "10.9999/missing", "2501.12345", "123456", "QEC-42", "ARR-2026-3TSPHGNZ1V8Y7T9E"],
            limit=5,
            timeout=10,
            transport=transport,
            cache_dir=None,
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(len(urls), 3)
        self.assertFalse(any("?search=" in u for u in urls))
        self.assertEqual(
            [h.url for h in res.hits],
            ["https://doi.org/10.1002/jgt.1006", "https://doi.org/10.1000/citing-2026"],
        )

        # Only non-OpenAlex terms -> not_applicable with 0 HTTP calls.
        urls.clear()
        na = prior_art._check_openalex(
            ["2501.12345", "35336848261", "QEC-7", "ARR-2026-3TSPHGNZ1V8Y7T9E"],
            limit=5,
            timeout=10,
            transport=transport,
            cache_dir=None,
        )
        self.assertEqual(na.status, "not_applicable")
        self.assertEqual(urls, [])

    def test_openalex_429_daily_budget_backoff_no_cache_persistence_and_telemetry(self) -> None:
        import email.message
        from urllib.error import HTTPError

        urlopen_calls = 0

        def fake_urlopen(request, timeout=20):
            nonlocal urlopen_calls
            urlopen_calls += 1
            hdrs = email.message.Message()
            hdrs["X-RateLimit-Limit-USD"] = "1"
            hdrs["X-RateLimit-Remaining-USD"] = "0.0004"
            hdrs["X-RateLimit-Cost-Required-USD"] = "0.001"
            hdrs["X-RateLimit-Reset"] = "54000"
            body = io.BytesIO(b'{"error":"Budget exceeded","reason":"daily_budget","ip":"203.0.113.55"}')
            raise HTTPError(request.full_url, 429, "Too Many Requests", hdrs, body)

        prior_art._reset_process_backoffs()
        try:
            with tempfile.TemporaryDirectory() as tmpdir:
                backoff_dir = pathlib.Path(tmpdir)
                test_oa_key = "fake-oa-key"
                with mock.patch.object(prior_art, "urlopen", side_effect=fake_urlopen):
                    # Two terms: must break immediately after first 429, never leak raw body IP.
                    first = prior_art._check_openalex(
                        ["budget-term-one", "budget-term-two"],
                        limit=5,
                        timeout=5,
                        transport=prior_art.default_transport,
                        api_key=test_oa_key,
                        cache_dir=None,
                        backoff_dir=backoff_dir,
                    )
                    self.assertEqual(urlopen_calls, 1)
                    self.assertEqual(first.status, "error")
                    self.assertNotIn("203.0.113.55", first.error or "")

                    # Verify disk backoff > 3600s (~54000s) persisted despite cache_dir=None (--no-cache).
                    backed_off, until_epoch, reason = prior_art._get_process_backoff_info(
                        "openalex:keyed", backoff_dir
                    )
                    self.assertTrue(backed_off)
                    self.assertEqual(reason, "daily_budget")
                    assert until_epoch is not None
                    self.assertGreater(until_epoch - time.time(), 50000.0)

                    # Fresh process with cache_dir=None (--no-cache) still respects persisted backoff.
                    prior_art._reset_process_backoffs()
                    second = prior_art._check_openalex(
                        ["budget-term-three"],
                        limit=5,
                        timeout=5,
                        transport=prior_art.default_transport,
                        api_key=test_oa_key,
                        cache_dir=None,
                        backoff_dir=backoff_dir,
                    )
                    self.assertEqual(urlopen_calls, 1)
                    self.assertEqual(second.status, "error")
                    self.assertIn("backoff", second.error or "")
                    self.assertIn("daily_budget", second.error or "")

                telemetry_path = backoff_dir / "openalex-usage.jsonl"
                self.assertTrue(telemetry_path.exists())
                raw_telemetry = telemetry_path.read_text(encoding="utf-8")
                self.assertNotIn(test_oa_key, raw_telemetry)
                lines = [json.loads(line) for line in raw_telemetry.splitlines() if line.strip()]
                self.assertEqual(len(lines), 2)
                self.assertEqual(lines[0]["remaining_usd"], "0.0004")
                self.assertEqual(lines[0]["reset_seconds"], "54000")
                self.assertEqual(lines[0]["reason"], "daily_budget")
                self.assertTrue(lines[0]["rate_limited"])
        finally:
            prior_art._reset_process_backoffs()

    def test_openalex_per_key_flock_coalesces_concurrent_stampede(self) -> None:
        import threading

        calls = 0
        calls_lock = threading.Lock()
        barrier = threading.Barrier(2)

        def slow_transport(_m: str, _u: str, _h: dict[str, str], _t: int) -> prior_art.HttpResponse:
            nonlocal calls
            with calls_lock:
                calls += 1
            time.sleep(0.15)
            return prior_art.HttpResponse(
                200,
                json.dumps(
                    {
                        "meta": {"count": 1},
                        "results": [
                            {
                                "id": "https://openalex.org/W777",
                                "doi": "https://doi.org/10.1000/stampede",
                                "display_name": "Stampede Work",
                                "publication_date": "2025-01-01",
                                "authorships": [],
                                "primary_location": {},
                            }
                        ],
                    }
                ),
            )

        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = pathlib.Path(tmpdir)
            results: list[prior_art.VenueResult] = []

            def worker() -> None:
                barrier.wait()
                results.append(
                    prior_art._check_openalex(
                        ["Concurrent Stampede Term"],
                        limit=5,
                        timeout=10,
                        transport=slow_transport,
                        cache_dir=cache_dir,
                    )
                )

            t1 = threading.Thread(target=worker)
            t2 = threading.Thread(target=worker)
            t1.start()
            t2.start()
            t1.join()
            t2.join()

            self.assertEqual(calls, 1)
            self.assertEqual(len(results), 2)
            self.assertTrue(all(r.status == "ok" and len(r.hits) == 1 for r in results))

    def test_arxiv_formats_multiword_queries_as_token_and(self) -> None:
        self.assertEqual(prior_art._format_arxiv_query("bi-Krull"), 'all:"bi-Krull"')
        self.assertEqual(
            prior_art._format_arxiv_query("totally p-adic Lehmer"),
            'all:"totally" AND all:"p-adic" AND all:"Lehmer"',
        )


if __name__ == "__main__":
    unittest.main()
