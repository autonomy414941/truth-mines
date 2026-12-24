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

    @unittest.skipUnless(shutil.which("lake") is not None, "real Lake binary not installed")
    def test_real_lean_results_spec_and_solution_audit(self) -> None:
        files: dict[str, str] = {
            "TruthMines/Core/Algebra/Base.lean": (
                "module\n"
                "@[expose] public section\n"
                "namespace TruthMines.Core.Algebra\n"
                "def CorePred (n : Nat) : Prop := n = n\n"
                "end TruthMines.Core.Algebra\n"
            ),
            "TruthMines/LegacyPkg/Basic.lean": (
                "namespace TruthMines.LegacyPkg\n"
                "def LegacyPred : Prop := True\n"
                "theorem legacy_ok : LegacyPred := trivial\n"
                "end TruthMines.LegacyPkg\n"
            ),
            "TruthMines/LegacyPkg/Main.lean": (
                "import TruthMines.LegacyPkg.Basic\n"
                "namespace TruthMines.LegacyPkg\n"
                "theorem main_ok : LegacyPred := legacy_ok\n"
                "end TruthMines.LegacyPkg\n"
            ),
            # Other valid Results package referenced by SpecOk.
            "TruthMines/Results/OtherSpec/Statement.lean": (
                "module\n"
                "@[expose] public section\n"
                "namespace TruthMines.Results.OtherSpec\n"
                "def OtherDef (n : Nat) : Prop := n = n\n"
                "def Claim.other : Prop := OtherDef 0\n"
                "end TruthMines.Results.OtherSpec\n"
            ),
            "TruthMines/Results/OtherSpec/Solution.lean": (
                "module\n"
                "public import TruthMines.Results.OtherSpec.Statement\n"
                "namespace TruthMines.Results.OtherSpec\n"
                "public theorem other : Claim.other := rfl\n"
                "end TruthMines.Results.OtherSpec\n"
            ),
            # Valid full Results/SpecOk package with Statement/Vocab.lean, deriving DecidableEq,
            # used helper theorem, mono + universe-polymorphic claims, Proof.lean, and Solution.lean.
            "TruthMines/Results/SpecOk/Statement/Vocab.lean": (
                "module\n"
                "public import TruthMines.Core.Algebra.Base\n"
                "public import TruthMines.Results.OtherSpec.Statement\n"
                "@[expose] public section\n"
                "namespace TruthMines.Results.SpecOk\n"
                "structure Widget where\n"
                "  val : Nat\n"
                "  deriving DecidableEq\n"
                "theorem helper_used : (0 : Nat) = 0 := rfl\n"
                "def GoodWidget (w : Widget) : Prop :=\n"
                "  TruthMines.Core.Algebra.CorePred w.val ∧\n"
                "  TruthMines.Results.OtherSpec.OtherDef w.val ∧\n"
                "  (helper_used = helper_used)\n"
                "end TruthMines.Results.SpecOk\n"
            ),
            "TruthMines/Results/SpecOk/Statement.lean": (
                "module\n"
                "public import TruthMines.Results.SpecOk.Statement.Vocab\n"
                "@[expose] public section\n"
                "namespace TruthMines.Results.SpecOk\n"
                "def Claim.mono : Prop := ∀ w : Widget, GoodWidget w\n"
                "def Claim.poly.{u, v} : Prop := ∀ (α : Type u) (β : Type v), α → β → True\n"
                "end TruthMines.Results.SpecOk\n"
            ),
            "TruthMines/Results/SpecOk/Proof.lean": (
                "module\n"
                "public import TruthMines.Results.SpecOk.Statement\n"
                "namespace TruthMines.Results.SpecOk\n"
                "public theorem prove_mono : Claim.mono := fun _ => ⟨rfl, rfl, rfl⟩\n"
                "end TruthMines.Results.SpecOk\n"
            ),
            "TruthMines/Results/SpecOk/Solution.lean": (
                "module\n"
                "public import TruthMines.Results.SpecOk.Statement\n"
                "import TruthMines.Results.SpecOk.Proof\n"
                "namespace TruthMines.Results.SpecOk\n"
                "public theorem mono : Claim.mono := prove_mono\n"
                "public theorem poly.{u, v} : Claim.poly.{u, v} := fun _ _ _ _ => trivial\n"
                "end TruthMines.Results.SpecOk\n"
            ),
            # Valid compat non-module Solution.lean importing module Statement.lean + legacy non-module proof.
            "TruthMines/Results/CompatNonMod/Statement.lean": (
                "module\n"
                "@[expose] public section\n"
                "namespace TruthMines.Results.CompatNonMod\n"
                "def Claim.ok : Prop := True\n"
                "end TruthMines.Results.CompatNonMod\n"
            ),
            "TruthMines/Results/CompatNonMod/Solution.lean": (
                "import TruthMines.Results.CompatNonMod.Statement\n"
                "import TruthMines.LegacyPkg.Basic\n"
                "namespace TruthMines.Results.CompatNonMod\n"
                "theorem ok : Claim.ok := TruthMines.LegacyPkg.legacy_ok\n"
                "end TruthMines.Results.CompatNonMod\n"
            ),
            # Negative: no Claim.* in Statement.lean.
            "TruthMines/Results/BadNoClaims/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadNoClaims\n"
                "def helper : Nat := 0\nend TruthMines.Results.BadNoClaims\n"
            ),
            # Negative: parameterized Claim.*.
            "TruthMines/Results/BadParamClaim/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadParamClaim\n"
                "def Claim.bad (n : Nat) : Prop := n = n\nend TruthMines.Results.BadParamClaim\n"
            ),
            # Negative: private Claim.*.
            "TruthMines/Results/BadPrivateClaim/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadPrivateClaim\n"
                "private def Claim.hidden : Prop := True\nend TruthMines.Results.BadPrivateClaim\n"
            ),
            # Negative: nested Claim.Sub.nested.
            "TruthMines/Results/BadNestedClaim/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadNestedClaim\n"
                "def Claim.Sub.nested : Prop := True\nend TruthMines.Results.BadNestedClaim\n"
            ),
            # Negative: Claim.* declared inside Statement/Vocab.lean.
            "TruthMines/Results/BadVocabClaim/Statement/Vocab.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadVocabClaim\n"
                "def Claim.misplaced : Prop := True\nend TruthMines.Results.BadVocabClaim\n"
            ),
            # Negative: opaque in Statement.lean.
            "TruthMines/Results/BadOpaque/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadOpaque\n"
                "opaque secret : Nat := 0\n"
                "def Claim.ok : Prop := secret = secret\nend TruthMines.Results.BadOpaque\n"
            ),
            # Negative: unreachable public theorem in Statement.lean.
            "TruthMines/Results/BadUnusedPubThm/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnusedPubThm\n"
                "theorem unused_pub : True := trivial\n"
                "def Claim.ok : Prop := True\nend TruthMines.Results.BadUnusedPubThm\n"
            ),
            # Negative: unreachable private theorem in Statement.lean.
            "TruthMines/Results/BadUnusedPrivThm/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnusedPrivThm\n"
                "private theorem unused_priv : True := trivial\n"
                "def Claim.ok : Prop := True\nend TruthMines.Results.BadUnusedPrivThm\n"
            ),
            # Negative: unreachable theorem in Statement/Vocab.lean.
            "TruthMines/Results/BadUnusedVocabThm/Statement/Vocab.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnusedVocabThm\n"
                "theorem unused_vocab : True := trivial\n"
                "def tag : Nat := 1\nend TruthMines.Results.BadUnusedVocabThm\n"
            ),
            "TruthMines/Results/BadUnusedVocabThm/Statement.lean": (
                "module\npublic import TruthMines.Results.BadUnusedVocabThm.Statement.Vocab\n"
                "@[expose] public section\nnamespace TruthMines.Results.BadUnusedVocabThm\n"
                "def Claim.ok : Prop := tag = 1\nend TruthMines.Results.BadUnusedVocabThm\n"
            ),
            # Negative: Statement.lean referencing legacy non-Core/non-Results module.
            "TruthMines/Results/BadLegacyDep/Statement.lean": (
                "import TruthMines.LegacyPkg.Basic\n"
                "namespace TruthMines.Results.BadLegacyDep\n"
                "def Claim.ok : Prop := TruthMines.LegacyPkg.LegacyPred\n"
                "end TruthMines.Results.BadLegacyDep\n"
            ),
            # Negative Solution cases sharing a valid Statement.lean each.
            "TruthMines/Results/BadMissingThm/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadMissingThm\n"
                "def Claim.a : Prop := True\ndef Claim.b : Prop := True\nend TruthMines.Results.BadMissingThm\n"
            ),
            "TruthMines/Results/BadMissingThm/Solution.lean": (
                "module\npublic import TruthMines.Results.BadMissingThm.Statement\n"
                "namespace TruthMines.Results.BadMissingThm\n"
                "public theorem a : Claim.a := trivial\nend TruthMines.Results.BadMissingThm\n"
            ),
            "TruthMines/Results/BadExtraThm/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadExtraThm\n"
                "def Claim.a : Prop := True\nend TruthMines.Results.BadExtraThm\n"
            ),
            "TruthMines/Results/BadExtraThm/Solution.lean": (
                "module\npublic import TruthMines.Results.BadExtraThm.Statement\n"
                "namespace TruthMines.Results.BadExtraThm\n"
                "public theorem a : Claim.a := trivial\n"
                "public theorem extra : True := trivial\nend TruthMines.Results.BadExtraThm\n"
            ),
            "TruthMines/Results/BadUnfolded/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnfolded\n"
                "def Claim.a : Prop := True\nend TruthMines.Results.BadUnfolded\n"
            ),
            "TruthMines/Results/BadUnfolded/Solution.lean": (
                "module\npublic import TruthMines.Results.BadUnfolded.Statement\n"
                "namespace TruthMines.Results.BadUnfolded\n"
                "public theorem a : True := trivial\nend TruthMines.Results.BadUnfolded\n"
            ),
            "TruthMines/Results/BadUnivSpec/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnivSpec\n"
                "def Claim.poly.{u, v} : Prop := ∀ (α : Type u) (β : Type v), α → β → True\n"
                "end TruthMines.Results.BadUnivSpec\n"
            ),
            "TruthMines/Results/BadUnivSpec/Solution.lean": (
                "module\npublic import TruthMines.Results.BadUnivSpec.Statement\n"
                "namespace TruthMines.Results.BadUnivSpec\n"
                "public theorem poly : Claim.poly.{0, 0} := fun _ _ _ _ => trivial\n"
                "end TruthMines.Results.BadUnivSpec\n"
            ),
            "TruthMines/Results/BadUnivDiag/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadUnivDiag\n"
                "def Claim.poly.{u, v} : Prop := ∀ (α : Type u) (β : Type v), α → β → True\n"
                "end TruthMines.Results.BadUnivDiag\n"
            ),
            "TruthMines/Results/BadUnivDiag/Solution.lean": (
                "module\npublic import TruthMines.Results.BadUnivDiag.Statement\n"
                "namespace TruthMines.Results.BadUnivDiag\n"
                "public theorem poly.{u} : Claim.poly.{u, u} := fun _ _ _ _ => trivial\n"
                "end TruthMines.Results.BadUnivDiag\n"
            ),
            "TruthMines/Results/BadSpoofMod/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadSpoofMod\n"
                "def Claim.real : Prop := True\nend TruthMines.Results.BadSpoofMod\n"
            ),
            "TruthMines/Results/BadSpoofMod/Fake.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadSpoofMod\n"
                "def Claim.spoof : Prop := True\nend TruthMines.Results.BadSpoofMod\n"
            ),
            "TruthMines/Results/BadSpoofMod/Solution.lean": (
                "module\npublic import TruthMines.Results.BadSpoofMod.Statement\n"
                "public import TruthMines.Results.BadSpoofMod.Fake\n"
                "namespace TruthMines.Results.BadSpoofMod\n"
                "public theorem real : Claim.real := trivial\n"
                "public theorem spoof : Claim.spoof := trivial\n"
                "end TruthMines.Results.BadSpoofMod\n"
            ),
            "TruthMines/Results/BadNoImport/Statement.lean": (
                "module\n@[expose] public section\nnamespace TruthMines.Results.BadNoImport\n"
                "def Claim.a : Prop := True\nend TruthMines.Results.BadNoImport\n"
            ),
            "TruthMines/Results/BadNoImport/Proof.lean": (
                "module\npublic import TruthMines.Results.BadNoImport.Statement\n"
                "namespace TruthMines.Results.BadNoImport\n"
                "public theorem helper : Claim.a := trivial\nend TruthMines.Results.BadNoImport\n"
            ),
            "TruthMines/Results/BadNoImport/Solution.lean": (
                "module\npublic import TruthMines.Results.BadNoImport.Proof\n"
                "namespace TruthMines.Results.BadNoImport\n"
                "public theorem a : Claim.a := helper\nend TruthMines.Results.BadNoImport\n"
            ),
        }

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "lakefile.toml").write_text(
                textwrap.dedent(
                    """\
                    name = "truth_mines_spec_test"
                    defaultTargets = ["TruthMines"]

                    [[lean_lib]]
                    name = "TruthMines"
                    globs = ["TruthMines.+"]
                    """
                ),
                encoding="utf-8",
            )
            for rel, src in files.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(src, encoding="utf-8")

            build_mods = [
                rel[:-5].replace("/", ".")
                for rel in sorted(files)
            ]
            proc = subprocess.run(
                ["lake", "build", *build_mods],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}")

            expected_pass = [
                "TruthMines/LegacyPkg/Main.lean",
                "TruthMines/Results/OtherSpec/Statement.lean",
                "TruthMines/Results/OtherSpec/Solution.lean",
                "TruthMines/Results/SpecOk/Statement/Vocab.lean",
                "TruthMines/Results/SpecOk/Statement.lean",
                "TruthMines/Results/SpecOk/Proof.lean",
                "TruthMines/Results/SpecOk/Solution.lean",
                "TruthMines/Results/CompatNonMod/Statement.lean",
                "TruthMines/Results/CompatNonMod/Solution.lean",
            ]
            expected_fail = [
                "TruthMines/Results/BadNoClaims/Statement.lean",
                "TruthMines/Results/BadParamClaim/Statement.lean",
                "TruthMines/Results/BadPrivateClaim/Statement.lean",
                "TruthMines/Results/BadNestedClaim/Statement.lean",
                "TruthMines/Results/BadVocabClaim/Statement/Vocab.lean",
                "TruthMines/Results/BadOpaque/Statement.lean",
                "TruthMines/Results/BadUnusedPubThm/Statement.lean",
                "TruthMines/Results/BadUnusedPrivThm/Statement.lean",
                "TruthMines/Results/BadUnusedVocabThm/Statement.lean",
                "TruthMines/Results/BadLegacyDep/Statement.lean",
                "TruthMines/Results/BadMissingThm/Solution.lean",
                "TruthMines/Results/BadExtraThm/Solution.lean",
                "TruthMines/Results/BadUnfolded/Solution.lean",
                "TruthMines/Results/BadUnivSpec/Solution.lean",
                "TruthMines/Results/BadUnivDiag/Solution.lean",
                "TruthMines/Results/BadSpoofMod/Solution.lean",
                "TruthMines/Results/BadNoImport/Solution.lean",
            ]
            all_targets = expected_pass + expected_fail

            # 1. Compiled batch mode (--compiled --require-compiled).
            compiled_results = verifier.verify_files(
                [root / rel for rel in all_targets],
                compiled=True,
                require_compiled=True,
                allow_no_theorems=True,
                timeout_seconds=120,
            )
            comp_by_rel = dict(zip(all_targets, compiled_results, strict=True))

            # 2. Single-file source mode parity on every target (parallelized for speed).
            src_results = verifier.verify_files(
                [root / rel for rel in all_targets],
                compiled=False,
                jobs=4,
                allow_no_theorems=True,
                timeout_seconds=120,
            )
            src_by_rel = dict(zip(all_targets, src_results, strict=True))

            for mode_label, by_rel in (("compiled", comp_by_rel), ("source", src_by_rel)):
                for rel in expected_pass:
                    res = by_rel[rel]
                    if mode_label == "compiled":
                        self.assertEqual(res.mode, "lake-compiled", f"{rel}: {res.errors}")
                    self.assertTrue(res.passed, f"[{mode_label}] expected PASS for {rel}, got errors={res.errors}")
                for rel in expected_fail:
                    res = by_rel[rel]
                    if mode_label == "compiled":
                        self.assertEqual(res.mode, "lake-compiled", f"{rel}: {res.errors}")
                    self.assertFalse(res.passed, f"[{mode_label}] expected FAIL for {rel}, but passed")

                # Verify private-name handling specifically catches private claims & private theorems.
                self.assertTrue(
                    any("must be public (not private)" in e for e in by_rel["TruthMines/Results/BadPrivateClaim/Statement.lean"].errors),
                    f"[{mode_label}] BadPrivateClaim errors={by_rel['TruthMines/Results/BadPrivateClaim/Statement.lean'].errors}",
                )
                self.assertTrue(
                    any("Unreachable theorem/lemma" in e for e in by_rel["TruthMines/Results/BadUnusedPrivThm/Statement.lean"].errors),
                    f"[{mode_label}] BadUnusedPrivThm errors={by_rel['TruthMines/Results/BadUnusedPrivThm/Statement.lean'].errors}",
                )
                self.assertTrue(
                    any("must directly import" in e for e in by_rel["TruthMines/Results/BadNoImport/Solution.lean"].errors),
                    f"[{mode_label}] BadNoImport errors={by_rel['TruthMines/Results/BadNoImport/Solution.lean'].errors}",
                )

                # Audit view assertions on SpecOk/Statement.lean and SpecOk/Solution.lean.
                for rel, expected_body_keys in (
                    (
                        "TruthMines/Results/SpecOk/Statement.lean",
                        ("TruthMines.Results.SpecOk.Claim.mono", "TruthMines.Results.SpecOk.Claim.poly"),
                    ),
                    (
                        "TruthMines/Results/SpecOk/Solution.lean",
                        ("TruthMines.Results.SpecOk.mono", "TruthMines.Results.SpecOk.poly"),
                    ),
                ):
                    res = by_rel[rel]
                    for key in expected_body_keys:
                        self.assertIn(key, res.claim_bodies, f"[{mode_label}] {rel} keys={list(res.claim_bodies)}")
                    defs_by_name = {d["name"]: d for d in res.claim_definitions}
                    for must_have in (
                        "TruthMines.Results.SpecOk.GoodWidget",
                        "TruthMines.Results.SpecOk.Widget",
                        "TruthMines.Results.SpecOk.helper_used",
                        "TruthMines.Results.OtherSpec.OtherDef",
                    ):
                        self.assertIn(must_have, defs_by_name, f"[{mode_label}] {rel} defs={set(defs_by_name)}")
                    widget_ctors = {c["name"] for c in defs_by_name["TruthMines.Results.SpecOk.Widget"].get("ctors", [])}
                    self.assertIn("TruthMines.Results.SpecOk.Widget.mk", widget_ctors)
                    self.assertNotIn("TruthMines.Core.Algebra.CorePred", defs_by_name)
                    self.assertNotIn("TruthMines.Results.SpecOk.Widget.mk.injEq", defs_by_name)
                    other_ext = res.external_claim_deps.get("TruthMines.Results.OtherSpec.Statement", ())
                    self.assertIn("TruthMines.Results.OtherSpec.OtherDef", other_ext)
                    self.assertNotIn("TruthMines.Core.Algebra.Base", res.external_claim_deps)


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


if __name__ == "__main__":
    unittest.main()
