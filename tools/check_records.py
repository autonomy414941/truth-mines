#!/usr/bin/env python3
"""Check that every Lean `@[open_question]` declaration carries `search_keys`.

Every Lean proposition marked `@[open_question]` under `TruthMines/` must carry
`search_keys`, so that frontier tools can index and search for it externally.

Usage, from the repository root:  python3 tools/check_records.py
"""
from __future__ import annotations

import re
from pathlib import Path

QUESTION = re.compile(r"@\[([^\]]*\bopen_question\b[^\]]*)\]\s*(?:def|abbrev)\s+(\S+)")


def question_problems(lean_file: Path) -> list[str]:
    """Name the open questions of one Lean file that carry no search keys."""
    return [
        f"{lean_file.as_posix()}: open question {name} has no search_keys. "
        f'Write @[open_question, search_keys "<name of the source>"].'
        for attributes, name in QUESTION.findall(lean_file.read_text(encoding="utf-8"))
        if "search_keys" not in attributes
    ]


def problems(root: Path) -> list[str]:
    found: list[str] = []
    truth_mines = root / "TruthMines"
    for lean_file in sorted(truth_mines.rglob("*.lean")) if truth_mines.is_dir() else []:
        found += question_problems(lean_file)
    return found


def main() -> int:
    found = problems(Path("."))
    for line in found:
        print(line)
    if found:
        print(f"{len(found)} problem(s) with open-question records.")
        return 1
    print("Open-question records are complete.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
