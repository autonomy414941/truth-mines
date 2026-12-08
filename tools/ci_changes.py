#!/usr/bin/env python3
"""Determine whether CI must run Lean verification for a git commit range.

Fails open (`run_lean=true`) whenever git refs are missing, zeroed, invalid,
or diff computation fails for any reason.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable
from dataclasses import dataclass
import pathlib
import subprocess
import sys

EXACT_TRIGGER_PATHS: frozenset[str] = frozenset(
    {
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
        "lean-toolchain",
        ".github/workflows/verify.yml",
        ".lake",
        "tools/verify_lean.py",
        "tools/ci_changes.py",
        "tools/test_tools.py",
        "frontier/__main__.py",
        "frontier/ranker.py",
        "frontier/lean_frontier.py",
        "frontier/test_ranker.py",
        "frontier/test_lean_frontier.py",
    }
)
TRIGGER_PREFIXES: tuple[str, ...] = (
    ".lake/",
)
LEAN_SUFFIX = ".lean"


@dataclass(frozen=True)
class ChangeDecision:
    run_lean: bool
    reason: str


def _normalize_path(path: str) -> str:
    normalized = path.strip().replace("\\", "/")
    while normalized.startswith("./"):
        normalized = normalized[2:]
    return normalized


def _triggers_lean_verify(path: str) -> bool:
    normalized = _normalize_path(path)
    if not normalized:
        return False
    return (
        normalized.endswith(LEAN_SUFFIX)
        or normalized in EXACT_TRIGGER_PATHS
        or normalized.startswith(TRIGGER_PREFIXES)
    )


def lean_verify_required(changed_paths: Iterable[str]) -> bool:
    """Return True if any changed path affects Lean verification or CI tooling."""
    return any(_triggers_lean_verify(path) for path in changed_paths)


def _is_missing_or_zero_ref(ref: str) -> bool:
    cleaned = ref.strip()
    return not cleaned or set(cleaned) == {"0"}


def _is_unsafe_ref(ref: str) -> bool:
    cleaned = ref.strip()
    return cleaned.startswith("-") or ".." in cleaned or any(ch.isspace() for ch in cleaned)


def _run_git(args: list[str], cwd: pathlib.Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


def _commit_exists(ref: str, cwd: pathlib.Path | None = None) -> bool:
    proc = _run_git(["cat-file", "-e", f"{ref}^{{commit}}"], cwd=cwd)
    return proc.returncode == 0


def decide_git_changes(
    base: str,
    head: str,
    *,
    merge_base: bool = False,
    cwd: pathlib.Path | None = None,
) -> ChangeDecision:
    """Evaluate changed paths between base and head commits, failing open on any error."""
    base_ref = base.strip()
    head_ref = head.strip()

    if _is_missing_or_zero_ref(base_ref):
        return ChangeDecision(True, f"base ref is empty or all-zeros ({base_ref!r}); failing open.")
    if _is_missing_or_zero_ref(head_ref):
        return ChangeDecision(True, f"head ref is empty or all-zeros ({head_ref!r}); failing open.")
    if _is_unsafe_ref(base_ref) or _is_unsafe_ref(head_ref):
        return ChangeDecision(True, "base or head ref syntax is invalid; failing open.")

    try:
        if not _commit_exists(base_ref, cwd=cwd):
            return ChangeDecision(True, f"base commit {base_ref!r} not found in local git history; failing open.")
        if not _commit_exists(head_ref, cwd=cwd):
            return ChangeDecision(True, f"head commit {head_ref!r} not found in local git history; failing open.")

        diff_args = ["diff", "--no-renames", "--name-only", "-z"]
        if merge_base:
            diff_args.extend([f"{base_ref}...{head_ref}", "--"])
        else:
            diff_args.extend([base_ref, head_ref, "--"])

        diff_proc = _run_git(diff_args, cwd=cwd)
    except (OSError, subprocess.SubprocessError) as exc:
        return ChangeDecision(True, f"git invocation failed ({exc}); failing open.")

    if diff_proc.returncode != 0:
        detail = diff_proc.stderr.strip() or f"exit status {diff_proc.returncode}"
        return ChangeDecision(True, f"git diff failed ({detail}); failing open.")

    changed_paths = [entry for entry in diff_proc.stdout.split("\0") if entry]
    matched = [path for path in changed_paths if _triggers_lean_verify(path)]
    if matched:
        preview = ", ".join(matched[:5])
        suffix = f" (+{len(matched) - 5} more)" if len(matched) > 5 else ""
        return ChangeDecision(
            True,
            f"Lean verification required ({len(matched)}/{len(changed_paths)} changed path(s) matched: {preview}{suffix}).",
        )
    return ChangeDecision(
        False,
        f"No Lean-relevant paths changed across {len(changed_paths)} changed path(s); skipping lean-verify.",
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Emit run_lean=true/false for GitHub Actions based on changed git paths."
    )
    parser.add_argument("--base", default="", help="Base commit SHA or ref.")
    parser.add_argument("--head", default="", help="Head commit SHA or ref.")
    parser.add_argument(
        "--merge-base",
        action="store_true",
        help="Use three-dot merge-base diff (<base>...<head>) for pull requests.",
    )
    parser.add_argument(
        "--repo",
        type=pathlib.Path,
        default=None,
        help="Git repository directory (defaults to current working directory).",
    )
    args = parser.parse_args(argv)

    decision = decide_git_changes(
        args.base,
        args.head,
        merge_base=args.merge_base,
        cwd=args.repo,
    )
    value = "true" if decision.run_lean else "false"
    sys.stdout.write(f"run_lean={value}\n")
    sys.stderr.write(f"{decision.reason}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
