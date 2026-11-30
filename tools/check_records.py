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

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_prior_art import DEFAULT_LIMIT  # noqa: E402

RECORD = "prior-work.md"
STATUS = re.compile(r"^- Overall status: `([a-z_]+)`", re.M)
LIMIT = re.compile(r"^- Results kept per query and venue: `(\d+)`", re.M)
TERMS = re.compile(r"^- Terms: queries=\[(.*?)\], declarations=\[(.*?)\], constants=\[(.*?)\]", re.M)
CHECKED = re.compile(r"^- Checked at \(UTC\): `(\d{4}-\d{2}-\d{2}T[0-9:]+Z)`", re.M)
VENUE_TABLE = "\n| Venue | Status | Queries | Hits | Notes |\n| :--- | :--- | ---: | ---: | :--- |\n"
VENUE_ROW = re.compile(r"\| `([^`|]+)` \| `([^`|]+)` \| \d+ \| \d+ \| .* \|")
QUESTION = re.compile(r"@\[([^\]]*\bopen_question\b[^\]]*)\]\s*(?:def|abbrev)\s+(\S+)")


def record_problems(directory: Path) -> list[str]:
    """Say what is wrong with the prior-work record of one experiment directory."""
    record = directory / RECORD
    command = f"python3 tools/check_prior_art.py --query '<name of the source>' --markdown > {record.as_posix()}"
    if not record.is_file():
        return [f"{directory.as_posix()}: no {RECORD}. Search before the work and keep the report: {command}"]
    text = record.read_text(encoding="utf-8")
    status, limit, terms = STATUS.search(text), LIMIT.search(text), TERMS.search(text)
    if not (status and limit and terms and CHECKED.search(text)):
        return [f"{record.as_posix()}: not a report of tools/check_prior_art.py. Replace it: {command}"]
    venue_rows = text.partition(VENUE_TABLE)[2].partition("\n\n")[0].splitlines()
    if not venue_rows:
        return [f"{record.as_posix()}: missing or empty venue table. Replace it: {command}"]
    problems = []
    for row in venue_rows:
        venue = VENUE_ROW.fullmatch(row)
        if not venue:
            problems.append(f"{record.as_posix()}: malformed row in the venue table. Replace it: {command}")
        elif venue[2] != "ok":
            problems.append(f"{record.as_posix()}: venue {venue[1]} reported {venue[2]}. Run it again: {command}")
    if not problems and status[1] == "incomplete":
        problems.append(f"{record.as_posix()}: a venue failed, so the search is incomplete. Run it again: {command}")
    if int(limit[1]) < DEFAULT_LIMIT:
        problems.append(f"{record.as_posix()}: kept {limit[1]} results per query and venue, fewer than the default "
                        f"{DEFAULT_LIMIT}; a cut list hides prior work. Run it again without --limit: {command}")
    if not any(part.strip() for part in terms.groups()):
        problems.append(f"{record.as_posix()}: the search had no terms. Search for the name of the source: {command}")
    return problems


def question_problems(lean_file: Path) -> list[str]:
    """Name the open questions of one Lean file that carry no search keys."""
    return [f"{lean_file.as_posix()}: open question {name} has no search_keys. "
            f'Write @[open_question, search_keys "<name of the source>"].'
            for attributes, name in QUESTION.findall(lean_file.read_text(encoding="utf-8"))
            if "search_keys" not in attributes]


def problems(root: Path) -> list[str]:
    found = []
    experiments = root / "experiments"
    for directory in sorted(p for p in experiments.iterdir() if p.is_dir()) if experiments.is_dir() else []:
        found += record_problems(directory.relative_to(root)) if root == Path(".") else record_problems(directory)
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
