"""Idempotently refresh frontier-map/data/ via an atomic staged build.

Usage, from the repository root:

    python3 frontier-map/refresh.py --mode full
    python3 frontier-map/refresh.py --mode fast
    python3 frontier-map/refresh.py --mode ours-only
    python3 frontier-map/refresh.py --mode drift-only
    python3 frontier-map/refresh.py --mode mentions-only --dry-run

The script seeds a temporary staging directory from existing CSVs, runs frontier-map/build.py
into staging, validates the output headers and row structure, and atomically replaces only files
whose contents changed. A failed or interrupted run never leaves frontier-map/data/ half-written.
"""
from __future__ import annotations

import argparse
import csv
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from frontiers import EXCLUDED_CLAIMS_FIELDS, FAMOUS_DATA_FIELDS
from landscape import COVERAGE_TIERS, LANDSCAPE_FIELDS
from venues import ALL_MATH_ARXIV_CATEGORIES

BUILD_SCRIPT = HERE / "build.py"
DEFAULT_OUT = HERE / "data"

EXPECTED_HEADERS = {
    "sources.csv": ["measure", "source", "value", "since"],
    "totals.csv": ["metric", "value"],
    "ours.csv": ["question", "statement", "in_library", "search_terms", "mentions", "places", "search_coverage"],
    "recall.csv": ["event", "date", "shown", "where"],
    "snapshot.csv": ["snapshot", "date", "commit"],
    "areas.csv": ["area", "open_then", "open_now", "solved_then", "solved_now", "flipped", "pull_requests", "unaimed", "open_issues"],
    "flips.csv": ["declaration", "area", "proof", "link"],
    "targets.csv": ["declaration", "area", "path", "new", "open_pull_requests", "open_issues", "oma_override", "local_status"],
    "collections.csv": ["collection", "registry", "formalized", "open_count", "claimed_or_solved", "unflagged_open", "link"],
    "external-targets.csv": ["id", "collection", "title", "area", "url", "oma_override", "source_registry", "local_status"],
    "repositories.csv": ["name", "created", "stars", "description", "kind"],
    "famous-frontiers.csv": list(FAMOUS_DATA_FIELDS),
    "excluded-and-claims.csv": list(EXCLUDED_CLAIMS_FIELDS),
    "landscape.csv": list(LANDSCAPE_FIELDS),
}

REQUIRED_BY_MODE = {
    "ours-only": ("sources.csv", "totals.csv", "ours.csv", "recall.csv", "famous-frontiers.csv", "excluded-and-claims.csv", "landscape.csv"),
    "drift-only": ("sources.csv", "totals.csv", "ours.csv", "recall.csv", "famous-frontiers.csv", "excluded-and-claims.csv", "landscape.csv"),
    "mentions-only": ("sources.csv", "totals.csv", "ours.csv", "recall.csv"),
    "fast": tuple(EXPECTED_HEADERS.keys()),
    "full": tuple(EXPECTED_HEADERS.keys()),
}


def build_command(
    mode: str,
    out_dir: Path,
    days: int = 30,
    repositories: int = 40,
    stackexchange_limit: int = 200,
    mathse_limit: int = 100,
    mentions_limit: int | None = None,
    cache: Path | None = None,
    oma_cache: Path | None = None,
) -> list[str]:
    """Construct the frontier-map/build.py command for the selected refresh mode."""
    cmd = [sys.executable, "-B", str(BUILD_SCRIPT), "--out", str(out_dir)]
    if cache is not None:
        cmd += ["--cache", str(cache)]
    if oma_cache is not None:
        cmd += ["--oma-cache", str(oma_cache)]
    if mode == "ours-only":
        cmd.append("--ours-only")
    elif mode == "drift-only":
        cmd += ["--ours-only", "--drift"]
    elif mode == "mentions-only":
        cmd.append("--mentions-only")
        if mentions_limit is not None:
            cmd += ["--mentions-limit", str(mentions_limit)]
    elif mode == "fast":
        cmd += [
            "--days", str(days),
            "--pull-requests",
            "--repositories", str(repositories),
            "--targets",
            "--external-targets",
            "--stackexchange-limit", str(stackexchange_limit),
            "--mathse-limit", str(mathse_limit),
            "--sources",
        ]
    elif mode == "full":
        cmd += [
            "--days", str(days),
            "--pull-requests",
            "--repositories", str(repositories),
            "--targets",
            "--external-targets",
            "--stackexchange-limit", str(stackexchange_limit),
            "--mathse-limit", str(mathse_limit),
            "--mentions",
            "--drift",
            "--sources",
        ]
        if mentions_limit is not None:
            cmd += ["--mentions-limit", str(mentions_limit)]
    else:
        raise ValueError(f"Unsupported refresh mode: {mode}")
    return cmd


def validate_staging(staging_dir: Path, mode: str) -> list[str]:
    """Validate that required CSV files exist, have expected headers, and parse cleanly."""
    errors = []
    files_to_check = list(REQUIRED_BY_MODE[mode])
    if mode in ("ours-only", "drift-only"):
        for optional_name in ("targets.csv", "external-targets.csv"):
            if (staging_dir / optional_name).is_file() and optional_name not in files_to_check:
                files_to_check.append(optional_name)

    for filename in files_to_check:
        path = staging_dir / filename
        if not path.is_file():
            errors.append(f"Missing expected output file: {filename}")
            continue
        with path.open(newline="", encoding="utf-8") as handle:
            reader = csv.reader(handle)
            header = next(reader, None)
            if header != EXPECTED_HEADERS[filename]:
                errors.append(
                    f"Unexpected header in {filename}: got {header!r}, expected {EXPECTED_HEADERS[filename]!r}"
                )
                continue
            row_count = 0
            for row in reader:
                row_count += 1
                if filename == "totals.csv":
                    if len(row) != 2:
                        errors.append(f"Malformed row in totals.csv: {row!r}")
                        break
                    try:
                        int(row[1])
                    except ValueError:
                        errors.append(f"Non-integer value in totals.csv for {row[0]!r}: {row[1]!r}")
                        break
                elif filename == "landscape.csv":
                    if len(row) != len(LANDSCAPE_FIELDS):
                        errors.append(f"Malformed row in landscape.csv: {row!r}")
                        break
                    if row[-1] not in COVERAGE_TIERS:
                        errors.append(f"Invalid coverage_tier in landscape.csv for {row[0]!r}: {row[-1]!r}")
                        break
                    for raw_count in row[2:-1]:
                        try:
                            int(raw_count)
                        except ValueError:
                            errors.append(f"Non-integer count in landscape.csv for {row[0]!r}: {raw_count!r}")
                            break
            if filename in ("sources.csv", "totals.csv") and row_count == 0:
                errors.append(f"Empty data file: {filename}")
            if filename == "landscape.csv" and row_count != len(ALL_MATH_ARXIV_CATEGORIES):
                errors.append(
                    f"Expected {len(ALL_MATH_ARXIV_CATEGORIES)} field rows in landscape.csv, got {row_count}"
                )
    return errors


def commit_staged_files(staging_dir: Path, out_dir: Path, dry_run: bool = False) -> list[str]:
    """Atomically replace only changed CSV files from staging_dir into out_dir."""
    out_dir.mkdir(parents=True, exist_ok=True)
    changed = []
    for staged in sorted(staging_dir.glob("*.csv")):
        dest = out_dir / staged.name
        new_bytes = staged.read_bytes()
        old_bytes = dest.read_bytes() if dest.is_file() else None
        if new_bytes == old_bytes:
            continue
        changed.append(staged.name)
        if not dry_run:
            tmp = out_dir / f".{staged.name}.tmp.{os.getpid()}"
            try:
                tmp.write_bytes(new_bytes)
                os.replace(tmp, dest)
            finally:
                if tmp.exists():
                    tmp.unlink()
    return changed


def refresh(
    mode: str = "full",
    out_dir: Path = DEFAULT_OUT,
    days: int = 30,
    repositories: int = 40,
    stackexchange_limit: int = 200,
    mathse_limit: int = 100,
    mentions_limit: int | None = None,
    cache: Path | None = None,
    oma_cache: Path | None = None,
    dry_run: bool = False,
    runner=subprocess.run,
) -> dict:
    """Run an idempotent, staged refresh of frontier-map data."""
    out_dir = Path(out_dir)
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    staging_dir = Path(tempfile.mkdtemp(prefix=".frontier-map-staging-", dir=str(out_dir.parent)))
    try:
        if out_dir.is_dir():
            for existing in out_dir.glob("*.csv"):
                shutil.copy2(existing, staging_dir / existing.name)

        cmd = build_command(
            mode=mode,
            out_dir=staging_dir,
            days=days,
            repositories=repositories,
            stackexchange_limit=stackexchange_limit,
            mathse_limit=mathse_limit,
            mentions_limit=mentions_limit,
            cache=cache,
            oma_cache=oma_cache,
        )
        runner(cmd, check=True)

        errors = validate_staging(staging_dir, mode)
        if errors:
            raise RuntimeError("Staging validation failed:\n" + "\n".join(errors))

        changed_files = commit_staged_files(staging_dir, out_dir, dry_run=dry_run)
        return {
            "mode": mode,
            "dry_run": dry_run,
            "changed": bool(changed_files),
            "changed_files": changed_files,
        }
    finally:
        shutil.rmtree(staging_dir, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--mode", choices=("full", "fast", "mentions-only", "ours-only", "drift-only"), default="full",
                        help="Refresh mode: full (all layers + drift), fast (skip mentions/drift), mentions-only, ours-only (zero-network), or drift-only.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Destination directory for CSV outputs.")
    parser.add_argument("--days", type=int, default=30, help="Length of the collection comparison window in days.")
    parser.add_argument("--repositories", type=int, default=40, metavar="N",
                        help="Number of top starred recent Lean repositories to fetch.")
    parser.add_argument("--stackexchange-limit", type=int, default=200, metavar="N",
                        help="Maximum number of top unaccepted MathOverflow questions from stackexchange.json to include.")
    parser.add_argument("--mathse-limit", type=int, default=100, metavar="N",
                        help="Maximum number of top unaccepted Math.SE questions from stackexchange.json to include.")
    parser.add_argument("--mentions-limit", type=int, default=None, metavar="N",
                        help="Optional cap on search keys refreshed during mentions-only or full runs.")
    parser.add_argument("--cache", type=Path, default=None, help="Cache path for google-deepmind/formal-conjectures.")
    parser.add_argument("--oma-cache", type=Path, default=None, help="Cache path for lefttosolve2/open-math-agents.")
    parser.add_argument("--dry-run", action="store_true",
                        help="Build and validate in staging without modifying the destination directory.")
    args = parser.parse_args()
    result = refresh(
        mode=args.mode,
        out_dir=args.out,
        days=args.days,
        repositories=args.repositories,
        stackexchange_limit=args.stackexchange_limit,
        mathse_limit=args.mathse_limit,
        mentions_limit=args.mentions_limit,
        cache=args.cache,
        oma_cache=args.oma_cache,
        dry_run=args.dry_run,
    )
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
