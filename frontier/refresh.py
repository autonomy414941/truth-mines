"""Idempotently refresh frontier/data/ and frontier/atlas.html via an atomic staged build.

Usage, from the repository root:

    python3 frontier/refresh.py --mode full
    python3 frontier/refresh.py --mode fast
    python3 frontier/refresh.py --mode ours-only
    python3 frontier/refresh.py --mode drift-only
    python3 frontier/refresh.py --mode mentions-only --dry-run
    python3 frontier/refresh.py --mode atlas-only

The script seeds a temporary staging directory from existing data files, runs frontier/build.py
into staging, validates every CSV, JSON, and HTML output invariant, and atomically replaces only
files whose contents changed. A failed or interrupted run never leaves frontier/ half-written.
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

from frontiers import CURATED_TIERS, PROBLEM_FIELDS, validate_problem_row
from landscape import COVERAGE_TIERS, LANDSCAPE_FIELDS
from venues import ALL_MATH_ARXIV_CATEGORIES

BUILD_SCRIPT = HERE / "build.py"
DEFAULT_OUT = HERE / "data"
DEFAULT_ATLAS = HERE / "atlas.html"
MENTION_FIELDS = ("key", "where", "title", "date", "link", "venue", "checked_at")

MODES = ("full", "fast", "mentions-only", "ours-only", "drift-only", "atlas-only")
STAGED_DATA_NAMES = ("problems.csv", "landscape.csv", "mentions.csv", "meta.json")


def build_command(
    mode: str,
    out_dir: Path,
    *,
    atlas_out: Path | None = None,
    curated: Path | None = None,
    days: int = 30,
    repositories: int = 40,
    stackexchange_limit: int = 200,
    mathse_limit: int = 100,
    mentions_limit: int | None = None,
    mentions_budget: int | None = None,
    drift_limit: int | None = None,
    cache: Path | None = None,
    oma_cache: Path | None = None,
) -> list[str]:
    """Construct the frontier/build.py command for the selected refresh mode."""
    cmd = [sys.executable, "-u", "-B", str(BUILD_SCRIPT), "--out", str(out_dir)]
    if atlas_out is not None:
        cmd += ["--atlas-out", str(atlas_out)]
    if curated is not None:
        cmd += ["--curated", str(curated)]
    if cache is not None:
        cmd += ["--cache", str(cache)]
    if oma_cache is not None:
        cmd += ["--oma-cache", str(oma_cache)]
    if mode == "atlas-only":
        cmd.append("--atlas-only")
    elif mode == "ours-only":
        cmd.append("--ours-only")
    elif mode == "drift-only":
        cmd += ["--ours-only", "--drift"]
        if drift_limit is not None:
            cmd += ["--drift-limit", str(drift_limit)]
    elif mode == "mentions-only":
        cmd.append("--mentions-only")
        if mentions_limit is not None:
            cmd += ["--mentions-limit", str(mentions_limit)]
        if mentions_budget is not None:
            cmd += ["--mentions-budget", str(mentions_budget)]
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
        if mentions_budget is not None:
            cmd += ["--mentions-budget", str(mentions_budget)]
        if drift_limit is not None:
            cmd += ["--drift-limit", str(drift_limit)]
    else:
        raise ValueError(f"Unsupported refresh mode: {mode}")
    return cmd


def validate_atlas_html(atlas_path: Path) -> list[str]:
    """Validate basic structural and privacy invariants on generated atlas.html."""
    if not atlas_path.is_file():
        return [f"Missing expected output file: {atlas_path.name}"]
    text = atlas_path.read_text(encoding="utf-8")
    errors: list[str] = []
    if not text.lstrip().startswith("<!DOCTYPE html>"):
        errors.append("atlas.html must begin with <!DOCTYPE html>")
    if 'id="atlas-data"' not in text:
        errors.append("atlas.html missing embedded atlas-data payload")
    if "/home/" in text:
        errors.append("atlas.html must not contain absolute /home/ paths")
    return errors


def validate_staging(staging_dir: Path, mode: str, *, atlas_path: Path | None = None) -> list[str]:
    """Validate that required data files and atlas.html exist and satisfy schema invariants."""
    errors: list[str] = []
    if atlas_path is not None:
        errors.extend(validate_atlas_html(atlas_path))
    if mode == "atlas-only":
        return errors

    problems_path = staging_dir / "problems.csv"
    problems_count = 0
    curated_count = 0
    if not problems_path.is_file():
        errors.append("Missing expected output file: problems.csv")
    else:
        seen_ids: set[str] = set()
        with problems_path.open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            if reader.fieldnames != list(PROBLEM_FIELDS):
                errors.append(
                    f"Unexpected header in problems.csv: got {reader.fieldnames!r}, expected {list(PROBLEM_FIELDS)!r}"
                )
            else:
                for line_no, row in enumerate(reader, start=2):
                    if None in row or any(v is None for v in row.values()):
                        errors.append(f"Malformed column count in problems.csv at line {line_no}")
                        break
                    problems_count += 1
                    rid = (row.get("id") or "").strip().lower()
                    if rid in seen_ids:
                        errors.append(f"Duplicate problem id in problems.csv: {row.get('id')!r}")
                        break
                    seen_ids.add(rid)
                    row_errs = validate_problem_row(row, line_no)
                    if row_errs:
                        errors.extend(row_errs[:3])
                        break
                    if row.get("tier") in CURATED_TIERS:
                        curated_count += 1
                if curated_count == 0:
                    errors.append("problems.csv contains zero curated rows")

    landscape_path = staging_dir / "landscape.csv"
    if not landscape_path.is_file():
        errors.append("Missing expected output file: landscape.csv")
    else:
        with landscape_path.open(newline="", encoding="utf-8") as handle:
            reader = csv.reader(handle)
            header = next(reader, None)
            if header != list(LANDSCAPE_FIELDS):
                errors.append(
                    f"Unexpected header in landscape.csv: got {header!r}, expected {list(LANDSCAPE_FIELDS)!r}"
                )
            else:
                row_count = 0
                seen_codes: set[str] = set()
                for row in reader:
                    row_count += 1
                    if len(row) != len(LANDSCAPE_FIELDS):
                        errors.append(f"Malformed row in landscape.csv: {row!r}")
                        break
                    code = row[0]
                    if code not in ALL_MATH_ARXIV_CATEGORIES or code in seen_codes:
                        errors.append(f"Invalid or duplicate field_code in landscape.csv: {code!r}")
                        break
                    seen_codes.add(code)
                    if row[-1] not in COVERAGE_TIERS:
                        errors.append(f"Invalid coverage_tier in landscape.csv for {code!r}: {row[-1]!r}")
                        break
                    for raw_count in row[2:-1]:
                        try:
                            if int(raw_count) < 0:
                                raise ValueError
                        except ValueError:
                            errors.append(f"Non-integer count in landscape.csv for {code!r}: {raw_count!r}")
                            break
                if row_count != len(ALL_MATH_ARXIV_CATEGORIES):
                    errors.append(
                        f"Expected {len(ALL_MATH_ARXIV_CATEGORIES)} field rows in landscape.csv, got {row_count}"
                    )

    mentions_path = staging_dir / "mentions.csv"
    if mentions_path.is_file():
        with mentions_path.open(newline="", encoding="utf-8") as handle:
            reader = csv.reader(handle)
            header = next(reader, None)
            if header != list(MENTION_FIELDS):
                errors.append(
                    f"Unexpected header in mentions.csv: got {header!r}, expected {list(MENTION_FIELDS)!r}"
                )

    meta_path = staging_dir / "meta.json"
    if not meta_path.is_file():
        errors.append("Missing expected output file: meta.json")
    else:
        try:
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            errors.append(f"Invalid JSON in meta.json: {exc}")
        else:
            if not isinstance(meta, dict):
                errors.append("meta.json root must be a JSON object")
            else:
                required_keys = ("collections", "generated_at", "mode", "recall", "sources", "totals")
                missing = [key for key in required_keys if key not in meta]
                if missing:
                    errors.append(f"meta.json missing required keys: {', '.join(missing)}")
                totals = meta.get("totals")
                if isinstance(totals, dict) and problems_count:
                    if totals.get("problems") != problems_count:
                        errors.append(
                            f"meta.json totals.problems ({totals.get('problems')}) != problems.csv row count ({problems_count})"
                        )
                recall = meta.get("recall")
                if isinstance(recall, dict):
                    caught = recall.get("caught")
                    total = recall.get("total")
                    if not isinstance(caught, int) or not isinstance(total, int) or caught < 0 or caught > total:
                        errors.append(f"Invalid recall counts in meta.json: {recall!r}")

    return errors


def _atomic_write_if_changed(src: Path, dest: Path, label: str, *, dry_run: bool) -> bool:
    if not src.is_file():
        return False
    new_bytes = src.read_bytes()
    old_bytes = dest.read_bytes() if dest.is_file() else None
    if new_bytes == old_bytes:
        return False
    if not dry_run:
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = dest.parent / f".{dest.name}.tmp.{os.getpid()}"
        try:
            tmp.write_bytes(new_bytes)
            os.replace(tmp, dest)
        finally:
            if tmp.exists():
                tmp.unlink()
    return True


def commit_staged_files(
    staging_dir: Path,
    out_dir: Path,
    *,
    staging_atlas: Path | None = None,
    atlas_out: Path | None = None,
    dry_run: bool = False,
) -> list[str]:
    """Atomically replace only changed data files and atlas.html from staging into destinations."""
    out_dir.mkdir(parents=True, exist_ok=True)
    changed: list[str] = []
    for name in STAGED_DATA_NAMES:
        staged = staging_dir / name
        if _atomic_write_if_changed(staged, out_dir / name, name, dry_run=dry_run):
            changed.append(name)
    if staging_atlas is not None and atlas_out is not None:
        if _atomic_write_if_changed(staging_atlas, atlas_out, atlas_out.name, dry_run=dry_run):
            changed.append(atlas_out.name)
    return changed


def refresh(
    mode: str = "full",
    out_dir: Path = DEFAULT_OUT,
    *,
    atlas_out: Path | None = None,
    curated: Path | None = None,
    days: int = 30,
    repositories: int = 40,
    stackexchange_limit: int = 200,
    mathse_limit: int = 100,
    mentions_limit: int | None = None,
    mentions_budget: int | None = None,
    drift_limit: int | None = None,
    cache: Path | None = None,
    oma_cache: Path | None = None,
    dry_run: bool = False,
    runner=subprocess.run,
) -> dict:
    """Run an idempotent, staged refresh of frontier data and atlas.html."""
    out_dir = Path(out_dir)
    resolved_atlas = Path(atlas_out) if atlas_out is not None else (out_dir.parent / "atlas.html")
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    staging_root = Path(tempfile.mkdtemp(prefix=".frontier-map-staging-", dir=str(out_dir.parent)))
    staging_data = staging_root / "data"
    staging_data.mkdir(parents=True, exist_ok=True)
    staging_atlas = staging_root / "atlas.html"
    try:
        if out_dir.is_dir():
            for name in STAGED_DATA_NAMES:
                existing = out_dir / name
                if existing.is_file():
                    shutil.copy2(existing, staging_data / name)

        cmd = build_command(
            mode=mode,
            out_dir=staging_data,
            atlas_out=staging_atlas,
            curated=curated,
            days=days,
            repositories=repositories,
            stackexchange_limit=stackexchange_limit,
            mathse_limit=mathse_limit,
            mentions_limit=mentions_limit,
            mentions_budget=mentions_budget,
            drift_limit=drift_limit,
            cache=cache,
            oma_cache=oma_cache,
        )
        runner(cmd, check=True)

        errors = validate_staging(staging_data, mode, atlas_path=staging_atlas)
        if errors:
            raise RuntimeError("Staging validation failed:\n" + "\n".join(errors))

        changed_files = commit_staged_files(
            staging_data,
            out_dir,
            staging_atlas=staging_atlas,
            atlas_out=resolved_atlas,
            dry_run=dry_run,
        )
        return {
            "mode": mode,
            "dry_run": dry_run,
            "changed": bool(changed_files),
            "changed_files": changed_files,
        }
    finally:
        shutil.rmtree(staging_root, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--mode", choices=MODES, default="full",
                        help="Refresh mode: full, fast, mentions-only, ours-only (zero-network), drift-only, or atlas-only.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Destination directory for data outputs.")
    parser.add_argument("--atlas-out", type=Path, default=None, help="Destination path for generated atlas.html.")
    parser.add_argument("--curated", type=Path, default=None, help="Optional override path for curated.csv.")
    parser.add_argument("--days", type=int, default=30, help="Length of the collection comparison window in days.")
    parser.add_argument("--repositories", type=int, default=40, metavar="N",
                        help="Number of top starred recent Lean repositories to fetch.")
    parser.add_argument("--stackexchange-limit", type=int, default=200, metavar="N",
                        help="Maximum number of top unaccepted MathOverflow questions from stackexchange.json to include.")
    parser.add_argument("--mathse-limit", type=int, default=100, metavar="N",
                        help="Maximum number of top unaccepted Math.SE questions from stackexchange.json to include.")
    parser.add_argument("--mentions-limit", type=int, default=None, metavar="N",
                        help="Optional cap on search keys refreshed during mentions-only or full runs.")
    parser.add_argument("--mentions-budget", type=int, default=None, metavar="SEC",
                        help="Optional wall-clock budget in seconds for mentions-only or full runs.")
    parser.add_argument("--drift-limit", type=int, default=None, metavar="N",
                        help="Optional cap on non-settled curated entries queried per-phrase during drift-only or full runs.")
    parser.add_argument("--cache", type=Path, default=None, help="Cache path for google-deepmind/formal-conjectures.")
    parser.add_argument("--oma-cache", type=Path, default=None, help="Cache path for lefttosolve2/open-math-agents.")
    parser.add_argument("--dry-run", action="store_true",
                        help="Build and validate in staging without modifying destination files.")
    args = parser.parse_args()
    result = refresh(
        mode=args.mode,
        out_dir=args.out,
        atlas_out=args.atlas_out,
        curated=args.curated,
        days=args.days,
        repositories=args.repositories,
        stackexchange_limit=args.stackexchange_limit,
        mathse_limit=args.mathse_limit,
        mentions_limit=args.mentions_limit,
        mentions_budget=args.mentions_budget,
        drift_limit=args.drift_limit,
        cache=args.cache,
        oma_cache=args.oma_cache,
        dry_run=args.dry_run,
    )
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
