"""Unified CLI for inspecting living frontier notes and checked Lean open questions."""
from __future__ import annotations

import argparse
import csv
import json
import sys
from dataclasses import asdict
from pathlib import Path

from frontier.lean_frontier import LeanFrontier, load_frontier
from frontier.notes_index import (
    ACTIVE_NOTE_STATUSES,
    VALID_NOTE_STATUSES,
    FrontierNote,
    load_notes,
)
from frontier.ranker import Investigation, Literal
from tools.check_prior_art import DEFAULT_UPSTREAM_REPO, format_markdown, run_prior_art_check

FRONTIER_DIR = Path(__file__).resolve().parent
REPO_ROOT = FRONTIER_DIR.parent
NOTES_DIR = FRONTIER_DIR / "notes"
MENTIONS_CSV = FRONTIER_DIR / "data" / "mentions.csv"


def read_mentions(path: Path) -> dict[str, set[tuple[str, str]]]:
    mentions: dict[str, set[tuple[str, str]]] = {}
    try:
        with path.open(encoding="utf-8", newline="") as source:
            for row in csv.DictReader(source):
                key, where, link = row.get("key"), row.get("where"), row.get("link")
                if key and where and link:
                    mentions.setdefault(key, set()).add((where, link))
    except FileNotFoundError:
        pass
    return mentions


def read_plan(path: Path) -> tuple[list[Investigation], list[str]]:
    plan = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(plan, dict) or plan.keys() - {"investigations", "attempted"}:
        raise ValueError("A plan must be an object with investigations and optional attempted names")
    entries = plan.get("investigations")
    if not isinstance(entries, list):
        raise ValueError("Plan investigations must be a list")
    attempted = plan.get("attempted", [])
    if not isinstance(attempted, list) or any(not isinstance(name, str) for name in attempted):
        raise ValueError("Plan attempted must be a list of investigation names")

    def literal(value: object) -> Literal:
        if not isinstance(value, str) or not value.removeprefix("!").strip():
            raise ValueError("A claim must name a Lean declaration, with optional ! for negation")
        return Literal(value.removeprefix("!"), not value.startswith("!"))

    investigations = []
    required = {"name", "seeks", "effort"}
    for entry in entries:
        if not isinstance(entry, dict) or not required <= entry.keys() <= required | {"requires"}:
            raise ValueError("An investigation needs name, seeks, effort, and optional requires")
        name = entry["name"]
        if not isinstance(name, str) or not name.strip():
            raise ValueError("An investigation needs a nonempty name")
        prerequisites = entry.get("requires", [])
        if not isinstance(prerequisites, list):
            raise ValueError(f"Investigation {name} requires a list of claims")
        investigations.append(
            Investigation(
                name,
                literal(entry["seeks"]),
                entry["effort"],
                frozenset(literal(value) for value in prerequisites),
            )
        )
    return investigations, attempted


def _format_notes_report(
    notes: tuple[FrontierNote, ...],
    *,
    show_all: bool = False,
    status_filter: str | None = None,
) -> str:
    counts = {status: 0 for status in VALID_NOTE_STATUSES}
    for note in notes:
        counts[note.status] = counts.get(note.status, 0) + 1

    if status_filter is not None:
        selected = [note for note in notes if note.status == status_filter]
    elif show_all:
        selected = list(notes)
    else:
        selected = [note for note in notes if note.status in ACTIVE_NOTE_STATUSES]

    lines = [
        "# Truth Mines Frontier Notes",
        (
            f"Total: {len(notes)} notes "
            f"(active={counts['active']}, hypothesis={counts['hypothesis']}, "
            f"obstructed={counts['obstructed']}, settled={counts['settled']})"
        ),
        (
            "Hypotheses and active leads are testable starting points under Mission Command, "
            "not fixed orders: deepen them if they yield truth, or record verified obstructions and pivot."
        ),
    ]

    section_order = (
        ("active", "Active frontiers"),
        ("hypothesis", "Open hypotheses & leads"),
        ("obstructed", "Verified obstructions"),
        ("settled", "Settled notes"),
    )
    for status, heading in section_order:
        group = [note for note in selected if note.status == status]
        if not group:
            continue
        lines.extend(["", f"## {heading} ({len(group)})"])
        for note in group:
            rel = f" [related: {', '.join(note.related)}]" if note.related else ""
            title = note.title or note.slug
            lines.append(f"- `{note.path}` — {title}{rel}")
            if note.summary:
                lines.append(f"  {note.summary}")

    if not selected:
        lines.extend(["", "No notes match the requested filter."])

    if not show_all and status_filter is None:
        lines.extend(
            [
                "",
                "Run `python3 -B -m frontier --all` for all notes, "
                "`python3 -B frontier/preflight.py <slug>` before starting work, "
                "or `python3 -B -m frontier --lean` for checked Lean `@[open_question]` claims.",
            ]
        )
    return "\n".join(lines)


def _emit_static_notice(snapshot: LeanFrontier) -> None:
    if snapshot.static:
        print(
            "# static scan (compiled .olean build incomplete; pass --checked to require kernel verification)",
            file=sys.stderr,
        )


def _run_lean_mode(args: argparse.Namespace, parser: argparse.ArgumentParser) -> int:
    try:
        snapshot = load_frontier(allow_static_fallback=not args.checked)
        if args.prior_art is not None:
            if args.prior_art not in snapshot.claims:
                raise ValueError(f"Unknown Lean question: {args.prior_art}")
            _emit_static_notice(snapshot)
            report = run_prior_art_check(
                declarations=[args.prior_art, *args.decl],
                queries=[*snapshot.search_keys.get(args.prior_art, ()), *args.query],
                constants=args.constant,
                upstream_repo=args.upstream_repo or DEFAULT_UPSTREAM_REPO,
                excluded_repos=["tomato414941/truth-mines"],
            )
            print(format_markdown(report), end="")
            return 2 if any(venue.status != "ok" for venue in report.venues) else 0

        investigations, attempted = read_plan(args.plan) if args.plan else ([], [])
        frontier = snapshot.rank(investigations, attempted)
        mentions = read_mentions(MENTIONS_CSV)
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))

    _emit_static_notice(snapshot)
    proofs = {item.literal.statement: item for item in snapshot.evidence}
    for claim in snapshot.claims:
        proof = proofs.get(claim)
        if proof is None:
            print(f"open {claim}")
            matched_keys = [key for key in dict.fromkeys(snapshot.search_keys.get(claim, ())) if key in mentions]
            if matched_keys:
                sources = set().union(*(mentions[key] for key in matched_keys))
                count = len({link for _, link in sources})
                places = ", ".join(sorted({where for where, _ in sources}))
                label = "mention" if count == 1 else "mentions"
                print(f"  outside: {count} recorded {label} for {', '.join(matched_keys)} ({places})")
        elif not args.open_only:
            verdict = "proved" if proof.literal.holds else "refuted"
            print(f"{verdict} {claim} by {proof.source}")
    for candidate in frontier.candidates:
        print(f"investigate {candidate.investigation.name}")
        if candidate.would_complete:
            print(f"  Could decide {', '.join(candidate.would_complete)}")
        print(f"  Advances {', '.join(candidate.advances)}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Inspect living frontier notes/hypotheses and checked Lean open questions."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="Inspect Lean @[open_question] claims.")
    mode.add_argument("--plan", type=Path, help="JSON file with Lean investigations and attempts.")
    mode.add_argument("--prior-art", metavar="CLAIM", help="Search external sources for a registered Lean claim.")
    parser.add_argument(
        "--checked",
        action="store_true",
        help="Require kernel-checked Lean build; disable static source fallback (--lean/--plan/--prior-art).",
    )
    parser.add_argument(
        "--open-only",
        action="store_true",
        help="Print only open Lean claims and their outside mentions (--lean/--plan).",
    )
    parser.add_argument("--all", action="store_true", dest="show_all", help="Include obstructed and settled notes.")
    parser.add_argument("--status", choices=VALID_NOTE_STATUSES, help="Filter frontier notes by status.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit frontier notes as JSON.")
    parser.add_argument("--query", action="append", default=[], help="Additional public search term (--prior-art).")
    parser.add_argument("--decl", action="append", default=[], help="Upstream Lean declaration name (--prior-art).")
    parser.add_argument("--constant", action="append", default=[], help="Distinctive public constant (--prior-art).")
    parser.add_argument("--upstream-repo", help="Upstream owner/repo for PR and issue search (--prior-art).")
    args = parser.parse_args()

    if args.prior_art is None and (args.query or args.decl or args.constant or args.upstream_repo):
        parser.error("Search terms and upstream repository require --prior-art")

    lean_mode = args.lean or args.plan is not None or args.prior_art is not None
    if args.checked and not lean_mode:
        parser.error("--checked requires --lean, --plan, or --prior-art")
    if args.open_only and not (args.lean or args.plan is not None):
        parser.error("--open-only requires --lean or --plan")
    if lean_mode:
        if args.show_all or args.status or args.as_json:
            parser.error("--all, --status, and --json apply to frontier notes mode, not --lean/--plan/--prior-art")
        return _run_lean_mode(args, parser)

    notes = load_notes(NOTES_DIR, repo_root=REPO_ROOT)
    if args.as_json:
        if args.status is not None:
            selected = [note for note in notes if note.status == args.status]
        elif args.show_all:
            selected = list(notes)
        else:
            selected = [note for note in notes if note.status in ACTIVE_NOTE_STATUSES]
        print(json.dumps([asdict(note) for note in selected], indent=2, ensure_ascii=False))
        return 0

    print(_format_notes_report(notes, show_all=args.show_all, status_filter=args.status))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
