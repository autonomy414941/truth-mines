#!/usr/bin/env python3
"""Clean weekly release auditor and publisher for Truth Mines.

Splits release verification (`audit`) from GitHub tagging and release creation
(`publish`) so Lean compilation can run on a credential-less build host while a
separate host validates the SHA-stamped report and publishes the release.
"""

from __future__ import annotations

import argparse
import collections
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

SCHEMA_VERSION = 1
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
TAG_RE = re.compile(r"^v[0-9A-Za-z._-]+$")
GITHUB_REMOTE_RE = re.compile(
    r"^(?:https?://github\.com/|ssh://git@github\.com/|git@github\.com:)([^/]+/[^/]+?)(?:\.git)?/?$"
)
PALOMAR_ID_RE = re.compile(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}")
SORRY_MARKERS = ("uses 'sorry'", "uses `sorry`")
REQUIRED_CHECKS = (
    "no_tracked_lake",
    "frontier_unit_tests",
    "tools_unit_tests",
    "check_records",
    "frontier_audit",
    "lake_build",
    "frontier_lean",
    "verify_lean",
)
SANITIZED_RESULT_KEYS = (
    "file",
    "passed",
    "mode",
    "lean_version",
    "wall_seconds",
    "exit_code",
    "theorems",
    "axioms",
    "types",
    "disallowed_axioms",
    "missing_axiom_reports",
    "broad_imports",
    "errors",
)


class ReleaseError(RuntimeError):
    """Raised when an audit or release validation check fails."""


def _positive_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid integer: {value!r}") from exc
    if parsed < 1:
        raise argparse.ArgumentTypeError("value must be >= 1")
    return parsed


def validate_git_ref(ref: str, *, label: str = "git ref") -> str:
    cleaned = ref.strip()
    if not cleaned:
        raise ReleaseError(f"Empty {label}.")
    if cleaned.startswith("-"):
        raise ReleaseError(f"Invalid {label} {cleaned!r}: must not start with '-'.")
    if any(ch.isspace() for ch in cleaned):
        raise ReleaseError(f"Invalid {label} {cleaned!r}: must not contain whitespace.")
    return cleaned


def validate_tag_name(tag: str) -> str:
    cleaned = validate_git_ref(tag, label="tag")
    if not TAG_RE.fullmatch(cleaned) or ".." in cleaned:
        raise ReleaseError(f"Invalid release tag {cleaned!r}.")
    return cleaned


def _run_checked(
    cmd: list[str],
    *,
    cwd: Path,
    capture_output: bool = False,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        text=True,
        capture_output=capture_output,
        env=env,
    )
    if proc.returncode != 0:
        detail = ""
        if capture_output:
            stderr = (proc.stderr or "").strip()
            stdout = (proc.stdout or "").strip()
            snippet = stderr or stdout
            if snippet:
                tail = "\n".join(snippet.splitlines()[-20:])
                detail = f"\n{tail}"
        raise ReleaseError(f"Command failed (exit {proc.returncode}): {' '.join(cmd)}{detail}")
    return proc


def git_output(repo: Path, *args: str) -> str:
    proc = _run_checked(["git", *args], cwd=repo, capture_output=True)
    return proc.stdout.strip()


def git_try(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=str(repo),
        text=True,
        capture_output=True,
    )


def resolve_commit_and_tree(repo: Path, ref: str) -> tuple[str, str]:
    safe_ref = validate_git_ref(ref)
    commit_sha = git_output(repo, "rev-parse", "--verify", f"{safe_ref}^{{commit}}")
    tree_sha = git_output(repo, "rev-parse", "--verify", f"{commit_sha}^{{tree}}")
    if not SHA_RE.fullmatch(commit_sha) or not SHA_RE.fullmatch(tree_sha):
        raise ReleaseError(f"Unexpected git object hashes for {safe_ref!r}: {commit_sha}, {tree_sha}")
    return commit_sha, tree_sha


def infer_github_repo(repo: Path, remote: str = "origin") -> str:
    safe_remote = validate_git_ref(remote, label="remote")
    url = git_output(repo, "remote", "get-url", safe_remote)
    match = GITHUB_REMOTE_RE.fullmatch(url.strip())
    if not match:
        raise ReleaseError(
            f"Could not infer GitHub OWNER/REPO from remote {safe_remote!r} URL {url!r}; "
            "pass --github-repo OWNER/REPO explicitly."
        )
    return match.group(1)


def list_tracked_lean_files(repo: Path, rev: str) -> list[str]:
    safe_rev = validate_git_ref(rev)
    proc = subprocess.run(
        ["git", "ls-tree", "-r", "-z", "--name-only", safe_rev],
        cwd=str(repo),
        capture_output=True,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise ReleaseError(f"git ls-tree failed for {safe_rev!r}: {err}")
    paths = []
    for raw in proc.stdout.split(b"\0"):
        if not raw:
            continue
        rel = raw.decode("utf-8")
        if not rel.endswith(".lean"):
            continue
        if rel == "lakefile.lean" or rel.startswith("tools/"):
            continue
        paths.append(rel)
    return sorted(paths)


def group_truth_mines_build_targets(lean_files: list[str]) -> list[tuple[str, list[str]]]:
    """Group TruthMines `.lean` files into sequential Lake build batches.

    Matches the package-level ordering used to avoid concurrent memory spikes
    across unrelated heavy kernel-reduction packages.
    """
    groups: dict[str, list[str]] = collections.defaultdict(list)
    seen: set[str] = set()
    for rel in sorted(lean_files):
        path = Path(rel)
        if path == Path("TruthMines/Frontier.lean"):
            group = "__frontier__"
        elif len(path.parts) == 2 and path.parts[0] == "TruthMines":
            group = "__root__"
        elif len(path.parts) >= 3 and path.parts[0] == "TruthMines":
            group = path.parts[1]
        else:
            continue
        parts = path.with_suffix("").parts
        if all(part and not part.startswith(".") and " " not in part for part in parts):
            mod = ".".join(parts)
            if mod not in seen:
                seen.add(mod)
                groups[group].append(mod)

    ordered: list[tuple[str, list[str]]] = []
    if "__frontier__" in groups:
        ordered.append(("TruthMines.Frontier", groups.pop("__frontier__")))
    root_mods = groups.pop("__root__", [])
    for name in sorted(groups):
        ordered.append((f"TruthMines/{name}", groups[name]))
    if root_mods:
        ordered.append(("TruthMines (root)", root_mods))
    return ordered


def find_sorry_lines(output: str) -> list[str]:
    return [
        line
        for line in output.splitlines()
        if any(marker in line for marker in SORRY_MARKERS)
    ]


def sanitize_verify_result(item: dict[str, Any]) -> dict[str, Any]:
    return {key: item[key] for key in SANITIZED_RESULT_KEYS if key in item}


def summarize_verify_results(
    results: Any,
    expected_files: list[str],
) -> tuple[int, dict[str, int]]:
    if not isinstance(results, list):
        raise ReleaseError("Audit report 'results' must be a JSON list.")
    if not expected_files:
        raise ReleaseError("No tracked Lean files found to audit.")

    expected_set = set(expected_files)
    seen_files: set[str] = set()
    total_theorems = 0
    mode_counts: dict[str, int] = {}
    non_compiled_truth_mines: list[tuple[str, str]] = []
    failed_files: list[str] = []

    for item in results:
        if not isinstance(item, dict):
            raise ReleaseError("Audit report contains a non-object result entry.")
        rel = item.get("file")
        if not isinstance(rel, str) or not rel:
            raise ReleaseError("Audit report result entry is missing 'file'.")
        if rel in seen_files:
            raise ReleaseError(f"Duplicate file entry in audit report: {rel}")
        seen_files.add(rel)

        if item.get("passed") is not True:
            failed_files.append(rel)
        if item.get("disallowed_axioms"):
            raise ReleaseError(f"Audit report entry for {rel} reports disallowed axioms.")
        if item.get("missing_axiom_reports"):
            raise ReleaseError(f"Audit report entry for {rel} reports missing axiom reports.")
        if item.get("broad_imports"):
            raise ReleaseError(f"Audit report entry for {rel} reports broad imports.")
        if item.get("errors"):
            raise ReleaseError(f"Audit report entry for {rel} reports errors.")

        mode = item.get("mode")
        if not isinstance(mode, str) or not mode:
            raise ReleaseError(f"Audit report entry for {rel} is missing 'mode'.")
        mode_counts[mode] = mode_counts.get(mode, 0) + 1

        if Path(rel).parts[:1] == ("TruthMines",) and mode != "lake-compiled":
            non_compiled_truth_mines.append((rel, mode))

        theorems = item.get("theorems")
        if not isinstance(theorems, list) or not all(isinstance(t, str) for t in theorems):
            raise ReleaseError(f"Audit report entry for {rel} has invalid 'theorems'.")
        total_theorems += len(theorems)

    if failed_files:
        raise ReleaseError(f"Audit report contains failed file(s): {failed_files[:10]}")

    missing = sorted(expected_set - seen_files)
    extra = sorted(seen_files - expected_set)
    if missing or extra:
        parts = []
        if missing:
            parts.append(f"missing {len(missing)} file(s) (e.g. {missing[:5]})")
        if extra:
            parts.append(f"unexpected {len(extra)} file(s) (e.g. {extra[:5]})")
        raise ReleaseError("Audit report file set does not match tracked Lean files: " + "; ".join(parts))

    if non_compiled_truth_mines:
        raise ReleaseError(
            "Expected all TruthMines files to verify in lake-compiled mode, got: "
            f"{non_compiled_truth_mines[:10]}"
        )

    if total_theorems == 0:
        raise ReleaseError("Expected at least one verified Lean theorem in the repository.")

    return total_theorems, dict(sorted(mode_counts.items()))


def _run_streaming_lake_build(cmd: list[str], *, cwd: Path) -> None:
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.stdout is None:
        raise ReleaseError(f"Failed to capture output stream for: {' '.join(cmd)}")
    sorry_hits: list[str] = []
    for line in proc.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        if any(marker in line for marker in SORRY_MARKERS):
            sorry_hits.append(line.rstrip("\n"))
    rc = proc.wait()
    if rc != 0:
        raise ReleaseError(f"Lake build failed (exit {rc}): {' '.join(cmd)}")
    if sorry_hits:
        raise ReleaseError(
            "Lake build emitted sorry warning(s):\n" + "\n".join(sorry_hits[:20])
        )


def _read_lakefile_text(workdir: Path) -> str:
    chunks = []
    for name in ("lakefile.toml", "lakefile.lean"):
        path = workdir / name
        if path.is_file():
            chunks.append(path.read_text(encoding="utf-8"))
    return "\n".join(chunks)


def run_audit(
    *,
    repo: Path,
    sha_ref: str,
    report_out: Path,
    jobs: int = 2,
    timeout: int = 900,
    lake_bin: str = "lake",
    lean_bin: str = "lean",
    python_bin: str = sys.executable,
    keep_workdir: bool = False,
) -> dict[str, Any]:
    repo_abs = repo.resolve()
    commit_sha, tree_sha = resolve_commit_and_tree(repo_abs, sha_ref)
    workdir = Path(tempfile.mkdtemp(prefix="truth-mines-release-audit-")).resolve()
    try:
        print(f"Checking out {commit_sha} cleanly into temporary workspace...")
        _run_checked(["git", "clone", "--no-checkout", "--", str(repo_abs), str(workdir)], cwd=repo_abs)
        _run_checked(["git", "checkout", "--detach", commit_sha], cwd=workdir)

        actual_sha = git_output(workdir, "rev-parse", "HEAD")
        actual_tree = git_output(workdir, "rev-parse", "HEAD^{tree}")
        if actual_sha != commit_sha or actual_tree != tree_sha:
            raise ReleaseError(
                f"Clean checkout mismatch: expected ({commit_sha}, {tree_sha}), "
                f"got ({actual_sha}, {actual_tree})"
            )

        tracked_lake = git_output(workdir, "ls-files", "--", ".lake")
        if tracked_lake:
            raise ReleaseError(f"Tracked files found under .lake/:\n{tracked_lake}")
        if (workdir / ".lake" / "build").exists():
            raise ReleaseError("Clean checkout unexpectedly contains .lake/build.")

        checks = {name: False for name in REQUIRED_CHECKS}
        checks["no_tracked_lake"] = True

        print("Running frontier unit tests...")
        _run_checked([python_bin, "-B", "-m", "unittest", "discover", "-s", "frontier", "-v"], cwd=workdir)
        checks["frontier_unit_tests"] = True

        print("Running tools unit tests...")
        _run_checked(
            [python_bin, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py", "-v"],
            cwd=workdir,
        )
        checks["tools_unit_tests"] = True

        print("Checking open-question records...")
        _run_checked([python_bin, "-B", "tools/check_records.py"], cwd=workdir)
        checks["check_records"] = True

        print("Running strict frontier audit...")
        _run_checked([python_bin, "-E", "-B", "-O", "frontier/audit_curated.py", "--strict"], cwd=workdir)
        checks["frontier_audit"] = True

        expected_files = list_tracked_lean_files(workdir, commit_sha)
        if not expected_files:
            raise ReleaseError("No tracked Lean files found in commit.")

        lakefile_text = _read_lakefile_text(workdir)
        if lakefile_text:
            if "mathlib" in lakefile_text.lower():
                print("Fetching Mathlib precompiled cache...")
                _run_checked([lake_bin, "exe", "cache", "get"], cwd=workdir)
            if "six-vs-seven" in lakefile_text.lower():
                for idx in range(4):
                    print(f"Building dependency target SixVsSeven.Check{idx}...")
                    _run_streaming_lake_build([lake_bin, "build", f"SixVsSeven.Check{idx}"], cwd=workdir)

            build_groups = group_truth_mines_build_targets(expected_files)
            if build_groups:
                total = len(build_groups)
                for idx, (label, mods) in enumerate(build_groups, start=1):
                    print(f"=== [{idx}/{total}] Building {label} ({len(mods)} module(s)) ===")
                    _run_streaming_lake_build([lake_bin, "build", *mods], cwd=workdir)
            else:
                _run_streaming_lake_build([lake_bin, "build"], cwd=workdir)
            checks["lake_build"] = True
        else:
            raise ReleaseError("Expected lakefile.toml or lakefile.lean in clean checkout.")

        print("Checking Lean frontier extraction...")
        _run_checked([python_bin, "-B", "-m", "frontier", "--lean"], cwd=workdir)
        checks["frontier_lean"] = True

        print(f"Auditing {len(expected_files)} tracked Lean file(s) with tools/verify_lean.py...")
        verify_cmd = [
            python_bin,
            "-B",
            "tools/verify_lean.py",
            "--compiled",
            "--jobs",
            str(jobs),
            "--allow-no-theorems",
            "--timeout",
            str(timeout),
            "--lean-bin",
            lean_bin,
            "--lake-bin",
            lake_bin,
            "--json",
            *expected_files,
        ]
        verify_proc = _run_checked(verify_cmd, cwd=workdir, capture_output=True)
        try:
            raw_report = json.loads(verify_proc.stdout)
        except json.JSONDecodeError as exc:
            raise ReleaseError(f"tools/verify_lean.py did not emit valid JSON: {exc}") from exc

        if raw_report.get("passed") is not True:
            raise ReleaseError("tools/verify_lean.py reported passed=false.")

        sanitized_results = [sanitize_verify_result(item) for item in raw_report.get("results", [])]
        theorem_count, mode_counts = summarize_verify_results(sanitized_results, expected_files)
        checks["verify_lean"] = True

        toolchain_path = workdir / "lean-toolchain"
        lean_toolchain = (
            toolchain_path.read_text(encoding="utf-8").strip() if toolchain_path.is_file() else ""
        )

        report: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "passed": True,
            "commit_sha": commit_sha,
            "tree_sha": tree_sha,
            "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "lean_toolchain": lean_toolchain,
            "clean_checkout": True,
            "checks": checks,
            "file_count": len(sanitized_results),
            "theorem_count": theorem_count,
            "mode_counts": mode_counts,
            "results": sanitized_results,
        }

        serialized = json.dumps(report, indent=2) + "\n"
        if str(workdir) in serialized:
            raise ReleaseError("Refusing to write audit report containing temporary workspace path.")

        report_out = report_out.resolve()
        report_out.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(prefix=".verify_report.", suffix=".tmp", dir=str(report_out.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(serialized)
            os.replace(tmp_name, report_out)
        except Exception:
            if os.path.exists(tmp_name):
                os.unlink(tmp_name)
            raise

        mode_summary = ", ".join(f"{k}={v}" for k, v in sorted(mode_counts.items()))
        print(
            f"Audit passed for {commit_sha}: {theorem_count} theorem(s) across "
            f"{len(sanitized_results)} file(s) ({mode_summary}). Report written to {report_out}"
        )
        return report
    finally:
        if keep_workdir:
            print(f"Kept temporary audit workspace: {workdir}")
        else:
            shutil.rmtree(workdir, ignore_errors=True)


def validate_audit_report(
    report: Any,
    *,
    repo: Path,
    branch: str,
) -> tuple[str, str, int, int, dict[str, int]]:
    if not isinstance(report, dict):
        raise ReleaseError("Audit report must be a JSON object.")
    if report.get("schema_version") != SCHEMA_VERSION:
        raise ReleaseError(
            f"Unsupported audit report schema_version: {report.get('schema_version')!r} "
            f"(expected {SCHEMA_VERSION})."
        )
    if report.get("passed") is not True:
        raise ReleaseError("Audit report did not pass (passed != true).")
    if report.get("clean_checkout") is not True:
        raise ReleaseError("Audit report must come from a clean checkout (clean_checkout != true).")

    checks = report.get("checks")
    if not isinstance(checks, dict):
        raise ReleaseError("Audit report is missing 'checks' mapping.")
    failed_checks = [name for name in REQUIRED_CHECKS if checks.get(name) is not True]
    if failed_checks:
        raise ReleaseError(f"Audit report has incomplete or failed checks: {', '.join(failed_checks)}")

    commit_sha = report.get("commit_sha")
    tree_sha = report.get("tree_sha")
    if not isinstance(commit_sha, str) or not SHA_RE.fullmatch(commit_sha):
        raise ReleaseError(f"Audit report has invalid commit_sha: {commit_sha!r}")
    if not isinstance(tree_sha, str) or not SHA_RE.fullmatch(tree_sha):
        raise ReleaseError(f"Audit report has invalid tree_sha: {tree_sha!r}")

    safe_branch = validate_git_ref(branch, label="branch")
    branch_sha, _ = resolve_commit_and_tree(repo, safe_branch)
    anc = git_try(repo, "merge-base", "--is-ancestor", commit_sha, branch_sha)
    if anc.returncode != 0:
        raise ReleaseError(
            f"Audited commit {commit_sha} is not an ancestor of {safe_branch} ({branch_sha})."
        )

    actual_tree = git_output(repo, "rev-parse", "--verify", f"{commit_sha}^{{tree}}")
    if actual_tree != tree_sha:
        raise ReleaseError(
            f"Audit report tree_sha {tree_sha} does not match commit {commit_sha} tree {actual_tree}."
        )

    expected_files = list_tracked_lean_files(repo, commit_sha)
    theorem_count, mode_counts = summarize_verify_results(report.get("results"), expected_files)

    if report.get("file_count") != len(expected_files):
        raise ReleaseError(
            f"Audit report file_count {report.get('file_count')!r} != {len(expected_files)}."
        )
    if report.get("theorem_count") != theorem_count:
        raise ReleaseError(
            f"Audit report theorem_count {report.get('theorem_count')!r} != {theorem_count}."
        )
    if report.get("mode_counts") != mode_counts:
        raise ReleaseError(
            f"Audit report mode_counts {report.get('mode_counts')!r} != {mode_counts!r}."
        )

    return commit_sha, tree_sha, len(expected_files), theorem_count, mode_counts


def _git_show_optional(repo: Path, rev: str, path: str) -> str | None:
    proc = git_try(repo, "show", f"{rev}:{path}")
    if proc.returncode != 0:
        return None
    return proc.stdout


def _added_subdirs(repo: Path, prev_tag: str | None, commit_sha: str, prefix: str) -> list[str]:
    if not prev_tag:
        return []
    diff_out = git_output(
        repo,
        "diff",
        "--name-status",
        "--diff-filter=A",
        f"{prev_tag}..{commit_sha}",
        "--",
        prefix,
    )
    names: set[str] = set()
    for line in diff_out.splitlines():
        parts = line.split("\t", 1)
        if len(parts) != 2:
            continue
        rel = parts[1].removeprefix(f"{prefix}/")
        top = rel.split("/", 1)[0]
        if top and not top.startswith(".") and top != "README.md":
            names.add(top.removesuffix(".lean"))
    return sorted(names)


def build_release_notes(
    *,
    repo: Path,
    commit_sha: str,
    prev_tag: str | None,
    tag: str,
    github_repo: str,
    commit_count: int,
    report: dict[str, Any],
) -> str:
    file_count = report["file_count"]
    theorem_count = report["theorem_count"]
    lean_toolchain = report.get("lean_toolchain") or "unknown"
    audited_at = report.get("audited_at_utc") or "unknown"

    meta_line = None
    meta_raw = _git_show_optional(repo, commit_sha, "frontier/data/meta.json")
    if meta_raw:
        try:
            totals = json.loads(meta_raw).get("totals", {})
            meta_line = (
                f"Frontier map totals: {totals.get('problems', '?')} problems, "
                f"{totals.get('curated', '?')} curated entries, "
                f"{totals.get('truth_mines_settled', '?')}/{totals.get('truth_mines_questions', '?')} "
                "settled Truth Mines Lean questions."
            )
        except json.JSONDecodeError:
            meta_line = None

    readme_text = _git_show_optional(repo, commit_sha, "README.md") or ""
    palomar_ids = sorted(set(PALOMAR_ID_RE.findall(readme_text)))

    new_lean = _added_subdirs(repo, prev_tag, commit_sha, "TruthMines")
    new_experiments = _added_subdirs(repo, prev_tag, commit_sha, "experiments")
    new_papers = _added_subdirs(repo, prev_tag, commit_sha, "papers")

    lines = [
        (
            f"Dated snapshot of Truth Mines at commit `{commit_sha}` "
            f"(clean cache-free build and full `tools/verify_lean.py` audit passing: "
            f"{theorem_count} theorems across {file_count} Lean files on `{lean_toolchain}`; "
            "MIT license, `CITATION.cff`, `.zenodo.json`, Sigstore + Software Heritage timestamping)."
        ),
        "",
        "### Snapshot summary",
        "",
        f"- Clean release audit completed (UTC): `{audited_at}` (`verify_report.json` attached).",
    ]
    if prev_tag:
        lines.append(
            f"- Commits since `{prev_tag}`: {commit_count} "
            f"([full diff](https://github.com/{github_repo}/compare/{prev_tag}...{tag}))."
        )
    else:
        lines.append(f"- Total commits: {commit_count}.")
    if palomar_ids:
        lines.append(f"- Registered Palomar entries recorded in `README.md`: {len(palomar_ids)}.")
    if meta_line:
        lines.append(f"- {meta_line}")

    for heading, items, root in (
        ("New or expanded Lean 4 modules (`TruthMines/`)", new_lean, "TruthMines"),
        ("New or expanded computational and proof directories (`experiments/`)", new_experiments, "experiments"),
        ("New or expanded papers (`papers/`)", new_papers, "papers"),
    ):
        if not items:
            continue
        lines.extend(["", f"### {heading} ({len(items)})", ""])
        for item in items:
            lines.append(f"- `{root}/{item}`")

    return "\n".join(lines) + "\n"


def _remote_tag_exists(repo: Path, remote: str, tag: str) -> bool:
    proc = git_try(repo, "ls-remote", "--tags", remote, f"refs/tags/{tag}")
    if proc.returncode != 0:
        raise ReleaseError(f"Failed to query remote {remote!r} for tag {tag!r}: {proc.stderr.strip()}")
    return bool(proc.stdout.strip())


def _verify_remote_tag_commit(repo: Path, remote: str, tag: str, commit_sha: str) -> None:
    proc = git_try(
        repo,
        "ls-remote",
        "--tags",
        remote,
        f"refs/tags/{tag}",
        f"refs/tags/{tag}^{{}}",
    )
    if proc.returncode != 0:
        raise ReleaseError(f"Failed to verify remote tag {tag!r}: {proc.stderr.strip()}")
    refs: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        parts = line.split("\t", 1)
        if len(parts) == 2:
            refs[parts[1].strip()] = parts[0].strip()
    deref = refs.get(f"refs/tags/{tag}^{{}}") or refs.get(f"refs/tags/{tag}")
    if deref != commit_sha:
        raise ReleaseError(
            f"Remote tag {tag!r} points to {deref!r}, expected commit {commit_sha}."
        )


def run_publish(
    *,
    repo: Path,
    report_path: Path,
    branch: str = "origin/main",
    remote: str = "origin",
    github_repo: str | None = None,
    tag: str | None = None,
    dry_run: bool = False,
    gh_bin: str = "gh",
) -> int:
    repo_abs = repo.resolve()
    report_abs = report_path.resolve()
    if not report_abs.is_file():
        raise ReleaseError(f"Audit report not found: {report_abs}")
    try:
        report = json.loads(report_abs.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ReleaseError(f"Invalid JSON in audit report {report_abs}: {exc}") from exc

    commit_sha, _tree_sha, file_count, theorem_count, _mode_counts = validate_audit_report(
        report, repo=repo_abs, branch=branch
    )

    safe_remote = validate_git_ref(remote, label="remote")
    resolved_tag = validate_tag_name(
        tag if tag is not None else f"v{datetime.now(timezone.utc).strftime('%Y.%m.%d')}"
    )
    resolved_github_repo = github_repo or infer_github_repo(repo_abs, safe_remote)

    local_tag = git_try(repo_abs, "rev-parse", "-q", "--verify", f"refs/tags/{resolved_tag}")
    if local_tag.returncode == 0:
        print(f"Tag {resolved_tag} already exists locally at {local_tag.stdout.strip()}; skipping.")
        return 0
    if not dry_run and _remote_tag_exists(repo_abs, safe_remote, resolved_tag):
        print(f"Tag {resolved_tag} already exists on remote {safe_remote}; skipping.")
        return 0

    prev_proc = git_try(
        repo_abs,
        "describe",
        "--tags",
        "--abbrev=0",
        "--match",
        "v*",
        commit_sha,
    )
    prev_tag = prev_proc.stdout.strip() if prev_proc.returncode == 0 else None
    if prev_tag:
        commit_count = int(git_output(repo_abs, "rev-list", "--count", f"{prev_tag}..{commit_sha}"))
        if commit_count == 0:
            print(f"No new commits since {prev_tag} at {commit_sha}; skipping release.")
            return 0
    else:
        commit_count = int(git_output(repo_abs, "rev-list", "--count", commit_sha))

    notes = build_release_notes(
        repo=repo_abs,
        commit_sha=commit_sha,
        prev_tag=prev_tag,
        tag=resolved_tag,
        github_repo=resolved_github_repo,
        commit_count=commit_count,
        report=report,
    )

    if dry_run:
        print(
            f"[dry-run] Would tag {resolved_tag} at {commit_sha} and publish to "
            f"{resolved_github_repo} ({theorem_count} theorems across {file_count} files)."
        )
        print()
        print(notes, end="")
        return 0

    _run_checked(
        ["git", "tag", "-a", resolved_tag, "-m", f"Truth Mines {resolved_tag}", commit_sha],
        cwd=repo_abs,
    )
    _run_checked(["git", "push", safe_remote, f"refs/tags/{resolved_tag}"], cwd=repo_abs)
    _verify_remote_tag_commit(repo_abs, safe_remote, resolved_tag, commit_sha)

    with tempfile.TemporaryDirectory(prefix="truth-mines-release-pub-") as pub_dir:
        pub_path = Path(pub_dir)
        notes_file = pub_path / "release-notes.md"
        asset_file = pub_path / "verify_report.json"
        notes_file.write_text(notes, encoding="utf-8")
        shutil.copyfile(report_abs, asset_file)
        _run_checked(
            [
                gh_bin,
                "release",
                "create",
                resolved_tag,
                "--repo",
                resolved_github_repo,
                "--verify-tag",
                "--title",
                f"Truth Mines {resolved_tag}",
                "--notes-file",
                str(notes_file),
                str(asset_file),
            ],
            cwd=repo_abs,
        )

    print(f"Published GitHub Release {resolved_tag} at {commit_sha} on {resolved_github_repo}.")
    return 0


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Clean weekly release auditor and GitHub Release publisher."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    audit_p = sub.add_parser(
        "audit",
        help="Run a clean cache-free build and full Lean/Python audit for a pinned commit.",
    )
    audit_p.add_argument("--repo", type=Path, default=Path("."), help="Local git repository path.")
    audit_p.add_argument("--sha", default="HEAD", help="Git ref or commit SHA to audit (default: HEAD).")
    audit_p.add_argument("--report-out", type=Path, required=True, help="Output path for verify_report.json.")
    audit_p.add_argument("--jobs", type=_positive_int, default=2, help="Source-fallback jobs for verify_lean.py.")
    audit_p.add_argument("--timeout", type=_positive_int, default=900, help="Timeout (seconds) for verify_lean.py.")
    audit_p.add_argument("--lake-bin", default=os.environ.get("LAKE_BIN", "lake"), help="Lake executable.")
    audit_p.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN", "lean"), help="Lean executable.")
    audit_p.add_argument(
        "--keep-workdir",
        action="store_true",
        help="Keep temporary clean checkout directory after audit (for debugging).",
    )

    pub_p = sub.add_parser(
        "publish",
        help="Validate a SHA-stamped audit report and publish a dated GitHub Release.",
    )
    pub_p.add_argument("--repo", type=Path, default=Path("."), help="Local git repository path.")
    pub_p.add_argument("--report", type=Path, required=True, help="Path to verify_report.json from `audit`.")
    pub_p.add_argument(
        "--branch",
        default="origin/main",
        help="Target branch ref that the audited commit must belong to (default: origin/main).",
    )
    pub_p.add_argument("--remote", default="origin", help="Git remote to push tags to (default: origin).")
    pub_p.add_argument("--github-repo", default=None, help="GitHub OWNER/REPO (inferred from remote if omitted).")
    pub_p.add_argument("--tag", default=None, help="Release tag (defaults to vYYYY.MM.DD in UTC).")
    pub_p.add_argument("--dry-run", action="store_true", help="Validate and print notes without tagging or releasing.")
    pub_p.add_argument("--gh-bin", default="gh", help="GitHub CLI executable.")

    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    try:
        if args.command == "audit":
            run_audit(
                repo=args.repo,
                sha_ref=args.sha,
                report_out=args.report_out,
                jobs=args.jobs,
                timeout=args.timeout,
                lake_bin=args.lake_bin,
                lean_bin=args.lean_bin,
                keep_workdir=args.keep_workdir,
            )
            return 0
        if args.command == "publish":
            return run_publish(
                repo=args.repo,
                report_path=args.report,
                branch=args.branch,
                remote=args.remote,
                github_repo=args.github_repo,
                tag=args.tag,
                dry_run=args.dry_run,
                gh_bin=args.gh_bin,
            )
    except ReleaseError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
