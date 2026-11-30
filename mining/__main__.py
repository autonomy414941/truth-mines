import argparse
import json
from pathlib import Path

from mining.frontier import Investigation, Literal
from mining.lean_frontier import load_frontier
from tools.check_prior_art import DEFAULT_UPSTREAM_REPO, format_markdown, run_prior_art_check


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


def main() -> int:
    parser = argparse.ArgumentParser(description="Read checked Lean questions and rank investigations.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", type=Path, help="JSON file with investigations and attempts.")
    mode.add_argument("--prior-art", metavar="CLAIM", help="Search external sources for a registered Lean claim.")
    parser.add_argument("--query", action="append", default=[], help="Additional public search term.")
    parser.add_argument("--decl", action="append", default=[], help="Upstream Lean declaration name.")
    parser.add_argument("--constant", action="append", default=[], help="Distinctive public constant or witness.")
    parser.add_argument("--upstream-repo", help="Upstream owner/repo for PR and issue search.")
    args = parser.parse_args()
    if args.prior_art is None and (args.query or args.decl or args.constant or args.upstream_repo):
        parser.error("Search terms and upstream repository require --prior-art")

    try:
        snapshot = load_frontier()
        if args.prior_art is not None:
            if args.prior_art not in snapshot.claims:
                raise ValueError(f"Unknown Lean question: {args.prior_art}")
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
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))

    proofs = {item.literal.statement: item for item in snapshot.evidence}
    for claim in snapshot.claims:
        proof = proofs.get(claim)
        if proof is None:
            print(f"open {claim}")
        else:
            verdict = "proved" if proof.literal.holds else "refuted"
            print(f"{verdict} {claim} by {proof.source}")
    for candidate in frontier.candidates:
        print(f"investigate {candidate.investigation.name}")
        if candidate.would_complete:
            print(f"  Could decide {', '.join(candidate.would_complete)}")
        print(f"  Advances {', '.join(candidate.advances)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
