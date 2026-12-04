#!/usr/bin/env python3
"""Check that the repository records its searches for prior work.

Two rules, both about results that may already be known outside this repository:

1. Every directory under experiments/ holds prior-work.md, the unedited Markdown report of
   tools/check_prior_art.py. The search must have finished in every venue, and it must have kept at
   least the default number of results per query and venue.
2. Every Lean proposition marked @[open_question] carries search_keys, so that tools can search
   for it outside.

Usage, from the repository root:  python3 tools/check_records.py
"""
from __future__ import annotations

import dataclasses
import re
import sys
from collections.abc import Collection
from pathlib import Path

if __package__:
    from .check_prior_art import DEFAULT_LIMIT
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check_prior_art import DEFAULT_LIMIT  # noqa: E402

RECORD = "prior-work.md"
STATUS = re.compile(r"^- Overall status: `([a-z_]+)`", re.M)
LIMIT = re.compile(r"^- Results kept per query and venue: `(\d+)`", re.M)
TERMS = re.compile(r"^- Terms: queries=\[(.*?)\], declarations=\[(.*?)\], constants=\[(.*?)\]", re.M)
CHECKED = re.compile(r"^- Checked at \(UTC\): `(\d{4}-\d{2}-\d{2}T[0-9:]+Z)`", re.M)
VENUE_TABLE = "\n| Venue | Status | Queries | Hits | Notes |\n| :--- | :--- | ---: | ---: | :--- |\n"
VENUE_ROW = re.compile(r"\| `([^`|]+)` \| `([^`|]+)` \| (\d+) \| (\d+) \| .* \|")
QUESTION = re.compile(r"@\[([^\]]*\bopen_question\b[^\]]*)\]\s*(?:def|abbrev)\s+(\S+)")


@dataclasses.dataclass(frozen=True)
class PriorWorkSummary:
    checked_at: str
    overall_status: str
    limit: int
    terms_present: bool
    venues: tuple[tuple[str, str, int, int], ...]
    malformed_rows: int

    @property
    def venue_statuses(self) -> dict[str, str]:
        return {venue: status for venue, status, _, _ in self.venues}

    @property
    def total_hits(self) -> int:
        return sum(hits for _, _, _, hits in self.venues)


def parse_prior_work_text(text: str) -> PriorWorkSummary | None:
    """Parse a Markdown report produced by tools/check_prior_art.py."""
    normalized = text.replace("\r\n", "\n")
    status, limit, terms, checked = (
        STATUS.search(normalized),
        LIMIT.search(normalized),
        TERMS.search(normalized),
        CHECKED.search(normalized),
    )
    if not (status and limit and terms and checked):
        return None
    venue_rows = normalized.partition(VENUE_TABLE)[2].partition("\n\n")[0].splitlines()
    venues: list[tuple[str, str, int, int]] = []
    malformed_rows = 0
    for row in venue_rows:
        match = VENUE_ROW.fullmatch(row)
        if not match:
            malformed_rows += 1
        else:
            venues.append((match[1], match[2], int(match[3]), int(match[4])))
    return PriorWorkSummary(
        checked_at=checked[1],
        overall_status=status[1],
        limit=int(limit[1]),
        terms_present=any(part.strip() for part in terms.groups()),
        venues=tuple(venues),
        malformed_rows=malformed_rows,
    )


def parse_prior_work_record(record: Path) -> PriorWorkSummary | None:
    """Parse one prior-work.md file, returning None if missing or not a tool report."""
    if not record.is_file():
        return None
    return parse_prior_work_text(record.read_text(encoding="utf-8"))


def record_problems(directory: Path, *, required_venues: Collection[str] = ()) -> list[str]:
    """Say what is wrong with the prior-work record of one experiment directory."""
    record = directory / RECORD
    command = f"python3 tools/check_prior_art.py --query '<name of the source>' --markdown > {record.as_posix()}"
    if not record.is_file():
        return [f"{directory.as_posix()}: no {RECORD}. Search before the work and keep the report: {command}"]
    summary = parse_prior_work_record(record)
    if summary is None:
        return [f"{record.as_posix()}: not a report of tools/check_prior_art.py. Replace it: {command}"]
    if not summary.venues and summary.malformed_rows == 0:
        return [f"{record.as_posix()}: missing or empty venue table. Replace it: {command}"]
    found = [
        f"{record.as_posix()}: malformed row in the venue table. Replace it: {command}"
        for _ in range(summary.malformed_rows)
    ]
    for venue_name, venue_status, _, _ in summary.venues:
        if venue_status != "ok":
            found.append(f"{record.as_posix()}: venue {venue_name} reported {venue_status}. Run it again: {command}")
    if not found and summary.overall_status == "incomplete":
        found.append(f"{record.as_posix()}: a venue failed, so the search is incomplete. Run it again: {command}")
    present = summary.venue_statuses
    for required in dict.fromkeys(required_venues):
        if required not in present:
            found.append(f"{record.as_posix()}: missing required venue {required}. Run it again: {command}")
    if summary.limit < DEFAULT_LIMIT:
        found.append(
            f"{record.as_posix()}: kept {summary.limit} results per query and venue, fewer than the default "
            f"{DEFAULT_LIMIT}; a cut list hides prior work. Run it again without --limit: {command}"
        )
    if not summary.terms_present:
        found.append(f"{record.as_posix()}: the search had no terms. Search for the name of the source: {command}")
    return found


def question_problems(lean_file: Path) -> list[str]:
    """Name the open questions of one Lean file that carry no search keys."""
    return [f"{lean_file.as_posix()}: open question {name} has no search_keys. "
            f'Write @[open_question, search_keys "<name of the source>"].'
            for attributes, name in QUESTION.findall(lean_file.read_text(encoding="utf-8"))
            if "search_keys" not in attributes]


def problems(root: Path, *, required_venues: Collection[str] = ()) -> list[str]:
    found = []
    experiments = root / "experiments"
    for directory in sorted(p for p in experiments.iterdir() if p.is_dir()) if experiments.is_dir() else []:
        target = directory.relative_to(root) if root == Path(".") else directory
        found += record_problems(target, required_venues=required_venues)
    for lean_file in sorted((root / "TruthMines").rglob("*.lean")) if (root / "TruthMines").is_dir() else []:
        found += question_problems(lean_file)
    return found


def main() -> int:
    found = problems(Path("."))
    for line in found:
        print(line)
    if found:
        print(f"{len(found)} problem(s) with prior-work records.")
        return 1
    print("Prior-work records are complete.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
