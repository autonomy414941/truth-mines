#!/usr/bin/env python3
"""Unit tests for tools/weekly_release.py."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import weekly_release  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args],
        cwd=str(repo),
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()


def _init_sample_repo(base: Path) -> tuple[Path, Path, str, str]:
    """Create a local repo + bare remote with two commits and an earlier release tag."""
    remote = base / "remote.git"
    subprocess.run(["git", "init", "--bare", str(remote)], check=True, capture_output=True)

    repo = base / "repo"
    repo.mkdir()
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "Test Author")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "remote", "add", "origin", str(remote))

    (repo / "README.md").write_text("Palomar: PALOMAR-2026-12-01-000001\n", encoding="utf-8")
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (repo / "lakefile.toml").write_text('name = "sample"\n', encoding="utf-8")
    (repo / "TruthMines" / "Alpha").mkdir(parents=True)
    (repo / "TruthMines" / "Alpha" / "Basic.lean").write_text("theorem alpha_ok : True := trivial\n", encoding="utf-8")
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", "Initial commit")
    first_sha = _git(repo, "rev-parse", "HEAD")
    _git(repo, "tag", "-a", "v2026.12.01", "-m", "Initial release", first_sha)

    (repo / "TruthMines" / "Beta").mkdir(parents=True)
    (repo / "TruthMines" / "Beta" / "Main.lean").write_text("theorem beta_ok : True := trivial\n", encoding="utf-8")
    (repo / "certificates" / "beta-cert").mkdir(parents=True)
    (repo / "certificates" / "beta-cert" / "README.md").write_text("notes\n", encoding="utf-8")
    (repo / "README.md").write_text(
        "Palomar: PALOMAR-2026-12-01-000001 and PALOMAR-2026-12-05-000002\n",
        encoding="utf-8",
    )
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", "Add Beta module")
    second_sha = _git(repo, "rev-parse", "HEAD")
    _git(repo, "push", "-u", "origin", "main")
    _git(repo, "push", "origin", "refs/tags/v2026.12.01")
    return repo, remote, first_sha, second_sha


def _make_valid_report(repo: Path, commit_sha: str) -> dict:
    tree_sha = _git(repo, "rev-parse", f"{commit_sha}^{{tree}}")
    files = weekly_release.list_tracked_lean_files(repo, commit_sha)
    results = []
    for rel in files:
        mode = "lake-compiled" if rel.startswith("TruthMines/") else "lean-source"
        results.append(
            {
                "file": rel,
                "passed": True,
                "mode": mode,
                "lean_version": "4.35.0",
                "wall_seconds": 0.1,
                "exit_code": 0,
                "theorems": [f"thm_{Path(rel).stem}"],
                "axioms": {f"thm_{Path(rel).stem}": []},
                "types": {f"thm_{Path(rel).stem}": "True"},
                "disallowed_axioms": {},
                "missing_axiom_reports": [],
                "broad_imports": [],
                "errors": [],
            }
        )
    mode_counts: dict[str, int] = {}
    for item in results:
        mode_counts[item["mode"]] = mode_counts.get(item["mode"], 0) + 1
    return {
        "schema_version": weekly_release.SCHEMA_VERSION,
        "passed": True,
        "commit_sha": commit_sha,
        "tree_sha": tree_sha,
        "audited_at_utc": "2026-12-10T00:00:00Z",
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "clean_checkout": True,
        "checks": {name: True for name in weekly_release.REQUIRED_CHECKS},
        "file_count": len(results),
        "theorem_count": len(results),
        "mode_counts": dict(sorted(mode_counts.items())),
        "results": results,
    }


class WeeklyReleaseHelpersTests(unittest.TestCase):
    def test_group_truth_mines_build_targets_orders_frontier_packages_root(self) -> None:
        files = [
            "certificates/demo/Check.lean",
            "TruthMines/Zeta/Main.lean",
            "TruthMines/Alpha/Sub/Helper.lean",
            "TruthMines/Alpha/Basic.lean",
            "TruthMines/Questions.lean",
            "TruthMines/Frontier.lean",
            "TruthMines/SunflowerBounds.lean",
        ]
        groups = weekly_release.group_truth_mines_build_targets(files)
        self.assertEqual(
            groups,
            [
                ("TruthMines.Frontier", ["TruthMines.Frontier"]),
                ("TruthMines/Alpha", ["TruthMines.Alpha.Basic", "TruthMines.Alpha.Sub.Helper"]),
                ("TruthMines/Zeta", ["TruthMines.Zeta.Main"]),
                ("TruthMines (root)", ["TruthMines.Questions", "TruthMines.SunflowerBounds"]),
            ],
        )

    def test_release_delegates_filtered_paths_to_ci(self) -> None:
        files = ["TruthMines/.Hidden.lean", "TruthMines/Bad Path.lean", "TruthMines/A.lean"]
        with mock.patch.object(weekly_release.lean_targets, "build_groups", return_value=[]) as group:
            self.assertEqual(weekly_release.group_truth_mines_build_targets(lean_files=files), [])
            self.assertEqual(list(group.call_args.args[0]), ["TruthMines/A.lean"])

    def test_find_sorry_lines_matches_both_quote_styles(self) -> None:
        sample = "info: ok\nwarning: declaration uses 'sorry'\nwarning: example uses `sorry`\n"
        self.assertEqual(
            weekly_release.find_sorry_lines(sample),
            ["warning: declaration uses 'sorry'", "warning: example uses `sorry`"],
        )

    def test_validate_git_ref_and_tag_name_reject_unsafe_inputs(self) -> None:
        for bad in ("", "  ", "--all", "main extra"):
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_git_ref(bad)
        for bad_tag in ("2026.12.10", "-v1", "v2026..12", "v2026/12"):
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_tag_name(bad_tag)
        self.assertEqual(weekly_release.validate_tag_name("v2026.12.10"), "v2026.12.10")

    def test_infer_github_repo_supports_https_and_ssh(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _git(repo, "init")
            _git(repo, "remote", "add", "origin", "https://github.com/org-x/repo-y.git")
            self.assertEqual(weekly_release.infer_github_repo(repo), "org-x/repo-y")
            _git(repo, "remote", "set-url", "origin", "git@github.com:org-x/repo-z.git")
            self.assertEqual(weekly_release.infer_github_repo(repo), "org-x/repo-z")
            _git(repo, "remote", "set-url", "origin", "/local/path/repo.git")
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.infer_github_repo(repo)


class WeeklyReleaseValidationAndPublishTests(unittest.TestCase):
    def test_validate_audit_report_accepts_valid_and_rejects_mismatches(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _remote, _first_sha, second_sha = _init_sample_repo(Path(tmp))
            valid = _make_valid_report(repo, second_sha)

            sha, tree, fcount, tcount, modes = weekly_release.validate_audit_report(
                valid, repo=repo, branch="origin/main"
            )
            self.assertEqual(sha, second_sha)
            self.assertEqual(fcount, 2)
            self.assertEqual(tcount, 2)
            self.assertEqual(modes, {"lake-compiled": 2})
            self.assertEqual(len(tree), 40)

            # Reject failed check
            bad_check = json.loads(json.dumps(valid))
            bad_check["checks"]["lake_build"] = False
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(bad_check, repo=repo, branch="origin/main")

            # Reject wrong tree_sha
            bad_tree = json.loads(json.dumps(valid))
            bad_tree["tree_sha"] = "0" * 40
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(bad_tree, repo=repo, branch="origin/main")

            # Reject missing file
            missing_file = json.loads(json.dumps(valid))
            missing_file["results"] = missing_file["results"][:1]
            missing_file["file_count"] = 1
            missing_file["theorem_count"] = 1
            missing_file["mode_counts"] = {"lake-compiled": 1}
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(missing_file, repo=repo, branch="origin/main")

            # Reject non-compiled TruthMines file
            non_compiled = json.loads(json.dumps(valid))
            non_compiled["results"][0]["mode"] = "lake-source"
            non_compiled["mode_counts"] = {"lake-compiled": 1, "lake-source": 1}
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(non_compiled, repo=repo, branch="origin/main")

            # Reject disallowed axioms even if passed=True was forged
            forged_ax = json.loads(json.dumps(valid))
            forged_ax["results"][0]["disallowed_axioms"] = {"thm_Basic": ["sorryAx"]}
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(forged_ax, repo=repo, branch="origin/main")

            # Reject commit not on origin/main
            _git(repo, "checkout", "-b", "side")
            (repo / "TruthMines" / "Beta" / "Main.lean").write_text(
                "theorem beta_ok : True := trivial\ntheorem side_ok : True := trivial\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "Side branch commit")
            side_sha = _git(repo, "rev-parse", "HEAD")
            side_report = _make_valid_report(repo, side_sha)
            with self.assertRaises(weekly_release.ReleaseError):
                weekly_release.validate_audit_report(side_report, repo=repo, branch="origin/main")

    def test_publish_dry_run_reads_pinned_commit_and_respects_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            repo, _remote, first_sha, second_sha = _init_sample_repo(base)

            # Dirty working tree should not affect notes built from pinned commit_sha.
            (repo / "README.md").write_text("UNCOMMITTED DIRTY README\n", encoding="utf-8")

            report_path = base / "report.json"
            report_path.write_text(json.dumps(_make_valid_report(repo, second_sha)), encoding="utf-8")

            # Guard: existing tag skips
            rc_existing = weekly_release.run_publish(
                repo=repo,
                report_path=report_path,
                branch="origin/main",
                github_repo="example/truth-mines",
                tag="v2026.12.01",
                dry_run=True,
            )
            self.assertEqual(rc_existing, 0)

            # Guard: 0 commits since previous tag skips
            first_report = base / "first.json"
            first_report.write_text(json.dumps(_make_valid_report(repo, first_sha)), encoding="utf-8")
            rc_noop = weekly_release.run_publish(
                repo=repo,
                report_path=first_report,
                branch="origin/main",
                github_repo="example/truth-mines",
                tag="v2026.12.10",
                dry_run=True,
            )
            self.assertEqual(rc_noop, 0)

            # Normal dry-run validates and prints notes without creating a tag
            notes = weekly_release.build_release_notes(
                repo=repo,
                commit_sha=second_sha,
                prev_tag="v2026.12.01",
                tag="v2026.12.10",
                github_repo="example/truth-mines",
                commit_count=1,
                report=json.loads(report_path.read_text(encoding="utf-8")),
            )
            self.assertIn(second_sha, notes)
            self.assertIn("`TruthMines/Beta`", notes)
            self.assertIn("`certificates/beta-cert`", notes)
            self.assertIn("Registered Palomar entries recorded in `README.md`: 2.", notes)
            self.assertNotIn("UNCOMMITTED DIRTY README", notes)

            rc_dry = weekly_release.run_publish(
                repo=repo,
                report_path=report_path,
                branch="origin/main",
                github_repo="example/truth-mines",
                tag="v2026.12.10",
                dry_run=True,
            )
            self.assertEqual(rc_dry, 0)
            self.assertNotEqual(
                subprocess.run(
                    ["git", "rev-parse", "-q", "--verify", "refs/tags/v2026.12.10"],
                    cwd=str(repo),
                    capture_output=True,
                ).returncode,
                0,
            )

    def test_publish_tags_pushes_and_invokes_gh_with_verify_report_asset(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            repo, remote, _first_sha, second_sha = _init_sample_repo(base)

            report_data = _make_valid_report(repo, second_sha)
            # Deliberately use a custom filename to verify publish stages it as verify_report.json.
            report_path = base / "custom_report_name.json"
            report_path.write_text(json.dumps(report_data, indent=2) + "\n", encoding="utf-8")

            capture_file = base / "gh_args.json"
            fake_gh = base / "fake_gh"
            fake_gh.write_text(
                f"""#!{sys.executable}
import json, pathlib, sys
args = sys.argv[1:]
asset = pathlib.Path(args[-1])
payload = {{
    "args": args,
    "asset_name": asset.name,
    "asset_exists": asset.is_file(),
    "asset_commit": json.loads(asset.read_text(encoding="utf-8"))["commit_sha"],
}}
pathlib.Path({str(capture_file)!r}).write_text(json.dumps(payload), encoding="utf-8")
""",
                encoding="utf-8",
            )
            fake_gh.chmod(fake_gh.stat().st_mode | stat.S_IXUSR)

            rc = weekly_release.run_publish(
                repo=repo,
                report_path=report_path,
                branch="origin/main",
                github_repo="example/truth-mines",
                tag="v2026.12.10",
                dry_run=False,
                gh_bin=str(fake_gh),
            )
            self.assertEqual(rc, 0)

            remote_deref = _git(remote, "rev-parse", "refs/tags/v2026.12.10^{commit}")
            self.assertEqual(remote_deref, second_sha)

            recorded = json.loads(capture_file.read_text(encoding="utf-8"))
            self.assertEqual(recorded["asset_name"], "verify_report.json")
            self.assertTrue(recorded["asset_exists"])
            self.assertEqual(recorded["asset_commit"], second_sha)
            self.assertIn("--verify-tag", recorded["args"])
            self.assertIn("--repo", recorded["args"])
            self.assertIn("example/truth-mines", recorded["args"])

    def test_audit_rejects_lake_sorry_warning_and_writes_clean_report_on_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            repo, _remote, _first_sha, second_sha = _init_sample_repo(base)
            # Leave a stale .lake/build in source repo to verify clean checkout ignores it.
            (repo / ".lake" / "build").mkdir(parents=True)
            (repo / ".lake" / "build" / "stale.olean").write_text("stale", encoding="utf-8")

            report_out = base / "out" / "verify_report.json"

            real_popen = subprocess.Popen

            # 1. Fail-closed when lake build emits a sorry warning
            def fake_run_checked(cmd, *, cwd, capture_output=False, env=None):
                if cmd[0] == "git":
                    return subprocess.run(
                        cmd, cwd=str(cwd), text=True, capture_output=True, check=True
                    )
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            def fake_popen_sorry(cmd, *args, **kwargs):
                if cmd[0] == "lake":
                    proc = mock.MagicMock()
                    proc.stdout = iter(["warning: TruthMines/Beta/Main.lean:1:0: declaration uses 'sorry'\n"])
                    proc.wait.return_value = 0
                    return proc
                return real_popen(cmd, *args, **kwargs)

            with mock.patch.object(weekly_release, "_run_checked", side_effect=fake_run_checked):
                with mock.patch.object(weekly_release.subprocess, "Popen", side_effect=fake_popen_sorry):
                    with self.assertRaises(weekly_release.ReleaseError) as ctx:
                        weekly_release.run_audit(repo=repo, sha_ref=second_sha, report_out=report_out)
            self.assertIn("sorry", str(ctx.exception))
            self.assertFalse(report_out.exists())

            # 2. Succeed cleanly and validate resulting report against repo
            verify_payload = {
                "passed": True,
                "results": _make_valid_report(repo, second_sha)["results"],
            }

            def fake_run_checked_pass(cmd, *, cwd, capture_output=False, env=None):
                if cmd[0] == "git":
                    return subprocess.run(
                        cmd, cwd=str(cwd), text=True, capture_output=True, check=True
                    )
                if len(cmd) >= 3 and cmd[2] == "tools/verify_lean.py":
                    return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(verify_payload), stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            def fake_popen_ok(cmd, *args, **kwargs):
                if cmd[0] == "lake":
                    proc = mock.MagicMock()
                    proc.stdout = iter(["Build completed successfully.\n"])
                    proc.wait.return_value = 0
                    return proc
                return real_popen(cmd, *args, **kwargs)

            with mock.patch.object(weekly_release, "_run_checked", side_effect=fake_run_checked_pass):
                with mock.patch.object(weekly_release.subprocess, "Popen", side_effect=fake_popen_ok):
                    report = weekly_release.run_audit(repo=repo, sha_ref=second_sha, report_out=report_out)

            self.assertTrue(report_out.is_file())
            loaded = json.loads(report_out.read_text(encoding="utf-8"))
            self.assertEqual(loaded, report)
            sha, _tree, fcount, tcount, _modes = weekly_release.validate_audit_report(
                loaded, repo=repo, branch="origin/main"
            )
            self.assertEqual(sha, second_sha)
            self.assertEqual(fcount, 2)
            self.assertEqual(tcount, 2)


if __name__ == "__main__":
    unittest.main()
