#!/usr/bin/env python3
"""Portfolio inventory, blind evaluation packet builder, and cross-judge aggregator.

Provides three deterministic commands over a Truth Mines repository:
- `inventory`: live portfolio summary across `experiments/`, `TruthMines/`, and `papers/`
- `packet`: neutral evaluation packet (blind and deterministically shuffled by default)
- `aggregate`: Borda-count and rank-spread aggregation across judge scorecards

Usage:
    python3 tools/blind_eval.py inventory
    python3 tools/blind_eval.py packet --blind --seed 42 --limit 10
    python3 tools/blind_eval.py aggregate judge_a.json judge_b.json
"""
from __future__ import annotations

import argparse
import collections
import csv
import dataclasses
import json
import random
import re
import sys
from collections.abc import Sequence
from pathlib import Path

if __package__:
    from . import check_records, check_submission
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import check_records  # noqa: E402
    import check_submission  # noqa: E402

_EXP_REF_RE = re.compile(r"experiments/([A-Za-z0-9._-]+)")
_LEAN_REF_RE = re.compile(r"TruthMines/([A-Za-z0-9_]+)")
_LEAN_THEOREM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|local|scoped|partial|nonrec)\s+)*(?:theorem|lemma)\b",
    re.M,
)
_LEAN_MODDOC_RE = re.compile(r"/-!(.*?)-/", re.S)
_MD_HEADING_RE = re.compile(r"^\s*#\s+(.+?)\s*$", re.M)
_SUBMISSION_TITLE_RE = re.compile(r"(?:^|\n)\s*(?:\|\s*`?title`?\s*\|\s*|\-\s*\*\*Title\*\*:\s*)(.+?)\s*(?:\|\s*)?(?:\n|$)", re.I)
_LATEX_ABSTRACT_RE = re.compile(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", re.S)
_LATEX_CMD_ARG_RE = re.compile(r"\\(?:textbf|textit|emph|texttt|mathrm|operatorname)\{([^{}]*)\}")
_LATEX_SIMPLE_CMD_RE = re.compile(r"\\[A-Za-z]+\*?(?:\[[^\]]*\])?")

_TIER_PRIORITY: dict[str, int] = {
    "millennium": 0,
    "landmark": 1,
    "frontier": 2,
    "watch": 3,
}

NEXT_ACTION_CHOICES: tuple[str, ...] = ("lean", "paper", "hexagon", "palomar", "hold")
MAX_SUMMARY_CHARS = 320

RUBRIC_SPEC: dict[str, object] = {
    "scores": {
        "stature": "1-5 integer: mathematical significance and difficulty of the target problem.",
        "completeness": "1-5 integer: how complete and self-contained the proved result is.",
        "verification": "1-5 integer: strength of independent machine verification and prior-work hygiene.",
    },
    "next_action": list(NEXT_ACTION_CHOICES),
    "weakness": "One concise sentence naming the primary weakness or remaining gap.",
}

SCORECARD_SCHEMA_EXAMPLE: dict[str, object] = {
    "judge": "model-or-reviewer-id",
    "rankings": [
        {
            "slug": "result-slug",
            "rank": 1,
            "stature": 4,
            "completeness": 4,
            "verification": 5,
            "next_action": "lean",
            "weakness": "Exact rational certificate is not yet formalized in Lean 4.",
        }
    ],
}


@dataclasses.dataclass(frozen=True)
class VerificationProfile:
    has_lean: bool
    lean_files: int
    lean_theorems: int
    lean_static_issues: tuple[str, ...]
    python_verifiers: int
    verifier_assert_lines: int
    test_files: int
    prior_work_status: str
    prior_work_venues: tuple[str, ...]
    prior_work_date: str | None
    has_paper: bool


@dataclasses.dataclass(frozen=True)
class ResultUnit:
    slug: str
    title: str
    claim_summary: str
    experiment_path: str | None
    lean_paths: tuple[str, ...]
    paper_path: str | None
    profile: VerificationProfile
    catalog_field: str | None
    catalog_status: str | None
    catalog_tier: str | None


@dataclasses.dataclass(frozen=True)
class JudgeEntry:
    slug: str
    rank: int
    stature: int | None
    completeness: int | None
    verification: int | None
    next_action: str
    weakness: str


@dataclasses.dataclass(frozen=True)
class JudgeScorecard:
    judge: str
    entries: tuple[JudgeEntry, ...]


@dataclasses.dataclass(frozen=True)
class ConsensusRow:
    slug: str
    borda_points: int
    mean_rank: float
    rank_spread: int
    judges_ranked: int
    mean_stature: float | None
    mean_completeness: float | None
    mean_verification: float | None
    modal_next_action: str
    judge_ranks: dict[str, int]
    weaknesses: tuple[str, ...]


def _norm_slug(name: str) -> str:
    return re.sub(r"[^a-z0-9]", "", name.lower())


def _kebab_case(name: str) -> str:
    step1 = re.sub(r"([a-z0-9])([A-Z])", r"\1-\2", name)
    step2 = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1-\2", step1)
    step3 = re.sub(r"[_\s]+", "-", step2)
    return re.sub(r"-+", "-", step3).strip("-").lower()


def _human_title_from_slug(slug: str) -> str:
    return " ".join(part.capitalize() for part in slug.split("-") if part)


def _normalize_summary(text: str, *, max_chars: int = MAX_SUMMARY_CHARS) -> str:
    collapsed = " ".join(text.split())
    if len(collapsed) <= max_chars:
        return collapsed
    cutoff = collapsed.rfind(" ", 0, max_chars - 3)
    if cutoff < max_chars // 2:
        cutoff = max_chars - 3
    return collapsed[:cutoff].rstrip(" ,;:") + "..."


def _clean_latex_text(raw: str) -> str:
    text = re.sub(r"(?<!\\)%[^\n]*", " ", raw)
    text = text.replace(r"\\", " ")
    for _ in range(3):
        updated = _LATEX_CMD_ARG_RE.sub(r"\1", text)
        if updated == text:
            break
        text = updated
    text = _LATEX_SIMPLE_CMD_RE.sub(" ", text)
    text = text.replace("{", "").replace("}", "").replace("~", " ")
    return " ".join(text.split())


def _extract_latex_braced_arg(text: str, macro: str) -> str | None:
    token = f"\\{macro}"
    idx = text.find(token)
    if idx == -1:
        return None
    pos = idx + len(token)
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if pos < n and text[pos] == "[":
        depth = 1
        pos += 1
        while pos < n and depth > 0:
            if text[pos] == "[":
                depth += 1
            elif text[pos] == "]":
                depth -= 1
            pos += 1
        while pos < n and text[pos].isspace():
            pos += 1
    if pos >= n or text[pos] != "{":
        return None
    depth = 1
    start = pos + 1
    pos = start
    while pos < n and depth > 0:
        if text[pos] == "\\" and pos + 1 < n:
            pos += 2
            continue
        if text[pos] == "{":
            depth += 1
        elif text[pos] == "}":
            depth -= 1
        pos += 1
    if depth != 0:
        return None
    return _clean_latex_text(text[start : pos - 1])


def _extract_markdown_first_paragraph(text: str) -> str:
    lines = text.splitlines()
    in_code_fence = False
    paragraph: list[str] = []
    continuation: list[str] = []
    collecting_continuation = False

    def finish() -> str:
        combined = " ".join(part.strip() for part in (*paragraph, *continuation) if part.strip())
        return combined

    for raw_line in lines:
        stripped = raw_line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            if paragraph:
                return finish()
            in_code_fence = not in_code_fence
            continue
        if in_code_fence:
            continue
        if not stripped:
            if collecting_continuation:
                if continuation:
                    return finish()
                continue
            if paragraph:
                if paragraph[-1].endswith((":", ",")):
                    collecting_continuation = True
                    continue
                return finish()
            continue
        if (
            stripped.startswith("#")
            or stripped.startswith("|")
            or stripped.startswith("<!--")
            or re.fullmatch(r"[-*_]{3,}", stripped)
        ):
            if paragraph:
                return finish()
            continue
        if collecting_continuation:
            if stripped.startswith(("- ", "* ", "+ ")):
                continuation.append(stripped[2:].strip())
            elif re.match(r"^\d+\.\s+", stripped):
                continuation.append(re.sub(r"^\d+\.\s+", "", stripped))
            else:
                continuation.append(stripped.lstrip(">").strip())
            continue
        if not paragraph and (
            stripped.startswith(("- ", "* ", "+ ")) or re.match(r"^\d+\.\s+", stripped)
        ):
            continue
        if stripped.startswith(">"):
            stripped = stripped.lstrip(">").strip()
            if not stripped:
                continue
        paragraph.append(stripped)

    return finish() if paragraph else ""


def _read_text_safe(path: Path, *, max_lines: int | None = None) -> str:
    if not path.is_file():
        return ""
    try:
        if max_lines is None:
            return path.read_text(encoding="utf-8", errors="replace")
        collected: list[str] = []
        with path.open(encoding="utf-8", errors="replace") as handle:
            for idx, line in enumerate(handle):
                if idx >= max_lines:
                    break
                collected.append(line)
        return "".join(collected)
    except OSError:
        return ""


def _ordered_lean_files(root: Path, lean_paths: Sequence[str]) -> list[Path]:
    files: list[Path] = []
    for rel_dir in lean_paths:
        topic_dir = root / rel_dir
        if topic_dir.is_dir():
            files.extend(sorted(topic_dir.rglob("*.lean")))
    return files


def _extract_title_and_summary(
    root: Path,
    slug: str,
    experiment_path: str | None,
    lean_paths: Sequence[str],
    paper_path: str | None,
) -> tuple[str, str]:
    title = ""
    summary = ""

    if experiment_path is not None:
        readme_text = _read_text_safe(root / experiment_path / "README.md")
        if readme_text:
            heading = _MD_HEADING_RE.search(readme_text)
            if heading:
                title = " ".join(heading.group(1).split())
            summary = _extract_markdown_first_paragraph(readme_text)

    if paper_path is not None and (not title or not summary):
        paper_dir = root / paper_path
        tex_text = _read_text_safe(paper_dir / "main.tex", max_lines=250)
        sub_text = _read_text_safe(paper_dir / "SUBMISSION.md")
        if not title:
            if tex_text:
                extracted = _extract_latex_braced_arg(tex_text, "title")
                if extracted:
                    title = extracted
            if not title and sub_text:
                sub_match = _SUBMISSION_TITLE_RE.search(sub_text)
                if sub_match:
                    title = " ".join(sub_match.group(1).strip("` ").split())
        if not summary:
            if tex_text:
                abs_match = _LATEX_ABSTRACT_RE.search(tex_text)
                if abs_match:
                    summary = _clean_latex_text(abs_match.group(1))
            if not summary and sub_text:
                sec = re.search(r"##\s+Abstract[^\n]*\n+(.*?)(?:\n##\s+|\Z)", sub_text, re.S | re.I)
                if sec:
                    summary = _extract_markdown_first_paragraph(sec.group(1))

    if lean_paths and (not title or not summary):
        lean_files = _ordered_lean_files(root, lean_paths)
        priority_names = {"MainBound.lean": 0, "Questions.lean": 1, "Main.lean": 2, "Basic.lean": 3}
        lean_files.sort(key=lambda p: (priority_names.get(p.name, 9), p.as_posix()))
        for lean_file in lean_files:
            content = _read_text_safe(lean_file, max_lines=120)
            doc_match = _LEAN_MODDOC_RE.search(content)
            if not doc_match:
                continue
            doc_body = doc_match.group(1)
            if not title:
                heading = _MD_HEADING_RE.search(doc_body)
                if heading:
                    title = " ".join(heading.group(1).split())
            if not summary:
                candidate = _extract_markdown_first_paragraph(doc_body)
                if candidate:
                    summary = candidate
            if title and summary:
                break

    if not title:
        title = _human_title_from_slug(slug)

    return title, _normalize_summary(summary) if summary else ""


def _build_verification_profile(
    root: Path,
    experiment_path: str | None,
    lean_paths: Sequence[str],
    paper_path: str | None,
) -> VerificationProfile:
    lean_files = _ordered_lean_files(root, lean_paths)
    lean_theorems = 0
    lean_issues: list[str] = []

    for lean_file in lean_files:
        text = _read_text_safe(lean_file)
        rel_posix = lean_file.relative_to(root).as_posix()
        stripped = check_submission.strip_lean_comments_and_strings(text)
        lean_theorems += len(_LEAN_THEOREM_RE.findall(stripped))
        for finding in check_submission.check_lean_static_text(
            text, rel_posix, stripped_text=stripped
        ):
            loc = f"{finding.path}:{finding.line}" if finding.line is not None else finding.path
            lean_issues.append(f"{loc}: {finding.message}")

    python_verifiers = 0
    verifier_assert_lines = 0
    test_files = 0
    prior_work_status = "missing"
    prior_work_venues: tuple[str, ...] = ()
    prior_work_date: str | None = None

    if experiment_path is not None:
        exp_dir = root / experiment_path
        python_verifiers = len(check_submission.discover_python_verifiers(exp_dir))

        for py_file in sorted(exp_dir.rglob("*.py")):
            rel_parts = py_file.relative_to(exp_dir).parts
            if any(
                part.startswith(".") or part in check_submission.SKIPPED_DIR_NAMES
                for part in rel_parts[:-1]
            ):
                continue
            if check_submission.is_python_test_file(py_file):
                test_files += 1
            else:
                try:
                    verifier_assert_lines += len(check_submission.find_verifier_asserts(py_file))
                except (SyntaxError, OSError, UnicodeDecodeError):
                    pass

        record_path = exp_dir / check_records.RECORD
        if record_path.is_file():
            summary = check_records.parse_prior_work_record(record_path)
            problems = check_records.record_problems(exp_dir)
            prior_work_status = "complete" if not problems else "incomplete"
            if summary is not None:
                prior_work_venues = tuple(venue for venue, _, _, _ in summary.venues)
                prior_work_date = summary.checked_at[:10]

    return VerificationProfile(
        has_lean=len(lean_files) > 0,
        lean_files=len(lean_files),
        lean_theorems=lean_theorems,
        lean_static_issues=tuple(lean_issues),
        python_verifiers=python_verifiers,
        verifier_assert_lines=verifier_assert_lines,
        test_files=test_files,
        prior_work_status=prior_work_status,
        prior_work_venues=prior_work_venues,
        prior_work_date=prior_work_date,
        has_paper=paper_path is not None,
    )


def _load_curated_rows(root: Path) -> list[dict[str, str]]:
    curated_path = root / "frontier-map" / "curated.csv"
    if not curated_path.is_file():
        return []
    try:
        with curated_path.open(encoding="utf-8", newline="") as handle:
            return list(csv.DictReader(handle))
    except OSError:
        return []


@dataclasses.dataclass
class _UnitBuilder:
    slug: str
    experiment_path: str | None = None
    lean_topics: set[str] = dataclasses.field(default_factory=set)
    paper_path: str | None = None
    catalog_candidates: list[tuple[int, int, str, dict[str, str]]] = dataclasses.field(
        default_factory=list
    )


def _link_lean_topics(
    exp_root: Path,
    exp_names: Sequence[str],
    exp_set: set[str],
    exp_by_norm: dict[str, str],
    lean_topics: Sequence[str],
    lean_set: set[str],
    curated_rows: Sequence[dict[str, str]],
    units: dict[str, _UnitBuilder],
) -> tuple[set[str], list[tuple[dict[str, str], set[str], set[str]]]]:
    linked_lean_topics: set[str] = set()
    for exp_name in exp_names:
        readme_text = _read_text_safe(exp_root / exp_name / "README.md")
        for topic in sorted(set(_LEAN_REF_RE.findall(readme_text)) & lean_set):
            units[exp_name].lean_topics.add(topic)
            linked_lean_topics.add(topic)

    curated_exp_refs: list[tuple[dict[str, str], set[str], set[str]]] = []
    for row in curated_rows:
        blob = " ".join(row.get(k, "") for k in ("evidence", "boundary", "source_url", "aliases"))
        row_exps = set(_EXP_REF_RE.findall(blob)) & exp_set
        row_leans = set(_LEAN_REF_RE.findall(blob)) & lean_set
        curated_exp_refs.append((row, row_exps, row_leans))
        if len(row_exps) == 1 and row_leans:
            target_exp = next(iter(row_exps))
            for topic in sorted(row_leans):
                units[target_exp].lean_topics.add(topic)
                linked_lean_topics.add(topic)

    for topic in lean_topics:
        matched_exp = exp_by_norm.get(_norm_slug(topic))
        if matched_exp is not None:
            units[matched_exp].lean_topics.add(topic)
            linked_lean_topics.add(topic)

    return linked_lean_topics, curated_exp_refs


def _promote_pure_lean_units(
    lean_topics: Sequence[str],
    linked_lean_topics: set[str],
    units: dict[str, _UnitBuilder],
) -> dict[str, set[str]]:
    topic_to_unit_slugs: dict[str, set[str]] = collections.defaultdict(set)
    for unit_slug, builder in units.items():
        for topic in builder.lean_topics:
            topic_to_unit_slugs[topic].add(unit_slug)

    for topic in lean_topics:
        if topic in linked_lean_topics:
            continue
        kebab = _kebab_case(topic)
        unit_slug = kebab if kebab not in units else f"lean-{kebab}"
        units[unit_slug] = _UnitBuilder(slug=unit_slug, lean_topics={topic})
        topic_to_unit_slugs[topic].add(unit_slug)

    return topic_to_unit_slugs


def _link_papers(
    papers_root: Path,
    paper_names: Sequence[str],
    exp_set: set[str],
    lean_set: set[str],
    topic_to_unit_slugs: dict[str, set[str]],
    units: dict[str, _UnitBuilder],
) -> dict[str, str]:
    unit_by_norm: dict[str, str] = {_norm_slug(slug): slug for slug in sorted(units)}
    for paper_name in paper_names:
        paper_rel = f"papers/{paper_name}"
        paper_norm = _norm_slug(paper_name)

        exact_slug = unit_by_norm.get(paper_norm)
        if exact_slug is not None and units[exact_slug].paper_path is None:
            units[exact_slug].paper_path = paper_rel
            continue

        paper_dir = papers_root / paper_name
        ref_text = (
            _read_text_safe(paper_dir / "SUBMISSION.md")
            + "\n"
            + _read_text_safe(paper_dir / "main.tex", max_lines=200)
        )
        ref_exps = sorted(set(_EXP_REF_RE.findall(ref_text)) & exp_set)
        ref_leans = sorted(set(_LEAN_REF_RE.findall(ref_text)) & lean_set)
        referenced_units: list[str] = []
        for exp_name in ref_exps:
            if exp_name not in referenced_units:
                referenced_units.append(exp_name)
        for topic in ref_leans:
            for unit_slug in sorted(topic_to_unit_slugs.get(topic, ())):
                if unit_slug not in referenced_units:
                    referenced_units.append(unit_slug)

        linked = False
        if referenced_units:
            for unit_slug in referenced_units:
                if units[unit_slug].paper_path is None:
                    units[unit_slug].paper_path = paper_rel
                    linked = True
            if linked:
                continue

        prefix_matches = [
            slug
            for norm, slug in unit_by_norm.items()
            if norm and paper_norm.startswith(norm) and units[slug].paper_path is None
        ]
        if len(prefix_matches) == 1:
            units[prefix_matches[0]].paper_path = paper_rel
            continue

        standalone_slug = paper_name if paper_name not in units else f"paper-{paper_name}"
        units[standalone_slug] = _UnitBuilder(slug=standalone_slug, paper_path=paper_rel)
        unit_by_norm[_norm_slug(standalone_slug)] = standalone_slug

    return unit_by_norm


def _attach_curated_metadata(
    curated_exp_refs: Sequence[tuple[dict[str, str], set[str], set[str]]],
    topic_to_unit_slugs: dict[str, set[str]],
    unit_by_norm: dict[str, str],
    units: dict[str, _UnitBuilder],
) -> None:
    for row_idx, (row, row_exps, row_leans) in enumerate(curated_exp_refs):
        row_id = row.get("id", "").strip()
        row_norm = _norm_slug(row_id)
        tier_rank = _TIER_PRIORITY.get(row.get("tier", "").strip().lower(), 99)

        matched_slugs: set[str] = set()
        for exp_name in row_exps:
            if exp_name in units:
                matched_slugs.add(exp_name)
        for topic in row_leans:
            matched_slugs.update(topic_to_unit_slugs.get(topic, ()))

        if row_norm in unit_by_norm:
            matched_slugs.add(unit_by_norm[row_norm])

        for slug in matched_slugs:
            exact_bonus = 0 if _norm_slug(slug) == row_norm else 1
            units[slug].catalog_candidates.append((exact_bonus, tier_rank, f"{row_idx:06d}:{row_id}", row))


def collect_portfolio(root: Path) -> list[ResultUnit]:
    """Discover and link all result units across experiments/, TruthMines/, papers/, and curated.csv."""
    resolved_root = root.resolve()

    exp_root = resolved_root / "experiments"
    exp_names = (
        sorted(p.name for p in exp_root.iterdir() if p.is_dir() and not p.name.startswith("."))
        if exp_root.is_dir()
        else []
    )
    exp_set = set(exp_names)

    lean_root = resolved_root / "TruthMines"
    lean_topics = (
        sorted(p.name for p in lean_root.iterdir() if p.is_dir() and not p.name.startswith("."))
        if lean_root.is_dir()
        else []
    )
    lean_set = set(lean_topics)

    papers_root = resolved_root / "papers"
    paper_names = (
        sorted(p.name for p in papers_root.iterdir() if p.is_dir() and not p.name.startswith("."))
        if papers_root.is_dir()
        else []
    )

    curated_rows = _load_curated_rows(resolved_root)

    units: dict[str, _UnitBuilder] = {}
    exp_by_norm: dict[str, str] = {}
    for exp_name in exp_names:
        units[exp_name] = _UnitBuilder(slug=exp_name, experiment_path=f"experiments/{exp_name}")
        exp_by_norm[_norm_slug(exp_name)] = exp_name

    linked_lean_topics, curated_exp_refs = _link_lean_topics(
        exp_root, exp_names, exp_set, exp_by_norm, lean_topics, lean_set, curated_rows, units
    )
    topic_to_unit_slugs = _promote_pure_lean_units(lean_topics, linked_lean_topics, units)
    unit_by_norm = _link_papers(
        papers_root, paper_names, exp_set, lean_set, topic_to_unit_slugs, units
    )
    _attach_curated_metadata(curated_exp_refs, topic_to_unit_slugs, unit_by_norm, units)

    results: list[ResultUnit] = []
    for slug in sorted(units):
        builder = units[slug]
        lean_paths = tuple(f"TruthMines/{topic}" for topic in sorted(builder.lean_topics))
        title, claim_summary = _extract_title_and_summary(
            resolved_root, slug, builder.experiment_path, lean_paths, builder.paper_path
        )
        profile = _build_verification_profile(
            resolved_root, builder.experiment_path, lean_paths, builder.paper_path
        )

        catalog_field: str | None = None
        catalog_status: str | None = None
        catalog_tier: str | None = None
        if builder.catalog_candidates:
            builder.catalog_candidates.sort(key=lambda item: (item[0], item[1], item[2]))
            chosen = builder.catalog_candidates[0][3]
            catalog_field = chosen.get("field", "").strip() or None
            catalog_status = chosen.get("status", "").strip() or None
            catalog_tier = chosen.get("tier", "").strip() or None

        results.append(
            ResultUnit(
                slug=slug,
                title=title,
                claim_summary=claim_summary,
                experiment_path=builder.experiment_path,
                lean_paths=lean_paths,
                paper_path=builder.paper_path,
                profile=profile,
                catalog_field=catalog_field,
                catalog_status=catalog_status,
                catalog_tier=catalog_tier,
            )
        )
    return results


def inventory_summary(units: Sequence[ResultUnit]) -> dict[str, int]:
    return {
        "total_results": len(units),
        "lean_backed": sum(1 for u in units if u.profile.has_lean),
        "paper_backed": sum(1 for u in units if u.profile.has_paper),
        "assert_free_python_verifiers": sum(
            1
            for u in units
            if u.profile.python_verifiers > 0 and u.profile.verifier_assert_lines == 0
        ),
        "complete_prior_work": sum(1 for u in units if u.profile.prior_work_status == "complete"),
    }


def _unit_to_dict(unit: ResultUnit, *, blind: bool = False) -> dict[str, object]:
    payload: dict[str, object] = {
        "slug": unit.slug,
        "title": unit.title,
        "claim_summary": unit.claim_summary,
        "experiment_path": unit.experiment_path,
        "lean_paths": list(unit.lean_paths),
        "paper_path": unit.paper_path,
        "catalog_field": unit.catalog_field,
        "profile": dataclasses.asdict(unit.profile),
    }
    if not blind:
        payload["catalog_status"] = unit.catalog_status
        payload["catalog_tier"] = unit.catalog_tier
    return payload


def format_inventory_markdown(units: Sequence[ResultUnit]) -> str:
    stats = inventory_summary(units)
    lines = [
        "# Portfolio inventory",
        "",
        f"- Total results: {stats['total_results']}",
        f"- Lean-backed results: {stats['lean_backed']}",
        f"- Paper-backed results: {stats['paper_backed']}",
        f"- Assert-free Python verifiers: {stats['assert_free_python_verifiers']}",
        f"- Complete prior-work records: {stats['complete_prior_work']}",
        "",
        "| Slug | Field | Tier | Status | Lean files | Theorems | Py verifiers | Asserts | Prior work | Paper |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- |",
    ]
    for u in units:
        p = u.profile
        prior_cell = f"{p.prior_work_status} ({len(p.prior_work_venues)}v)" if p.prior_work_venues else p.prior_work_status
        lines.append(
            f"| `{u.slug}` | {u.catalog_field or '-'} | {u.catalog_tier or '-'} | "
            f"{u.catalog_status or '-'} | {p.lean_files} | {p.lean_theorems} | "
            f"{p.python_verifiers} | {p.verifier_assert_lines} | {prior_cell} | "
            f"{'yes' if p.has_paper else 'no'} |"
        )
    return "\n".join(lines)


def build_packet_units(
    units: Sequence[ResultUnit],
    *,
    blind: bool = True,
    seed: int = 0,
    limit: int | None = None,
    only_unformalized: bool = False,
) -> list[ResultUnit]:
    selected = [u for u in units if not (only_unformalized and u.profile.has_lean)]
    if blind:
        rng = random.Random(seed)
        rng.shuffle(selected)
        selected = [
            dataclasses.replace(u, catalog_tier=None, catalog_status=None) for u in selected
        ]
    if limit is not None:
        selected = selected[:limit]
    return selected


def format_packet_markdown(
    items: Sequence[ResultUnit],
    *,
    blind: bool,
    seed: int,
) -> str:
    mode_label = f"blind (seed={seed}, tier/status stripped, order shuffled)" if blind else "unblinded (sorted)"
    lines = [
        "# Portfolio evaluation packet",
        "",
        f"- Mode: {mode_label}",
        f"- Items: {len(items)}",
        "",
        "## Rubric",
        "",
        "- Score each item from 1 to 5 on `stature`, `completeness`, and `verification`.",
        "- Assign a unique positive integer `rank` (1 is highest).",
        "- Name one concrete primary `weakness`.",
        f"- Choose `next_action` from: {', '.join(f'`{a}`' for a in NEXT_ACTION_CHOICES)}.",
        "",
        "## Expected JSON output schema",
        "",
        "```json",
        json.dumps(SCORECARD_SCHEMA_EXAMPLE, indent=2),
        "```",
        "",
        "## Candidate results",
        "",
    ]

    for idx, unit in enumerate(items, start=1):
        p = unit.profile
        lines.append(f"### {idx}. `{unit.slug}`: {unit.title}")
        if unit.claim_summary:
            lines.append("")
            lines.append(unit.claim_summary)
        lines.append("")
        meta_parts = []
        if unit.catalog_field:
            meta_parts.append(f"field=`{unit.catalog_field}`")
        if not blind:
            if unit.catalog_tier:
                meta_parts.append(f"tier=`{unit.catalog_tier}`")
            if unit.catalog_status:
                meta_parts.append(f"status=`{unit.catalog_status}`")
        if unit.experiment_path:
            meta_parts.append(f"experiment=`{unit.experiment_path}`")
        if unit.lean_paths:
            meta_parts.append("lean=" + ", ".join(f"`{lp}`" for lp in unit.lean_paths))
        if unit.paper_path:
            meta_parts.append(f"paper=`{unit.paper_path}`")
        if meta_parts:
            lines.append("- Paths and scope: " + "; ".join(meta_parts))
        prior_desc = p.prior_work_status
        if p.prior_work_venues:
            prior_desc += f" ({len(p.prior_work_venues)} venues"
            if p.prior_work_date:
                prior_desc += f", {p.prior_work_date}"
            prior_desc += ")"
        lines.append(
            f"- Verification: lean_files={p.lean_files}, lean_theorems={p.lean_theorems}, "
            f"lean_static_issues={len(p.lean_static_issues)}, python_verifiers={p.python_verifiers}, "
            f"verifier_assert_lines={p.verifier_assert_lines}, test_files={p.test_files}, "
            f"prior_work={prior_desc}, has_paper={'yes' if p.has_paper else 'no'}"
        )
        if p.lean_static_issues:
            lines.append("- Lean static issues: " + "; ".join(p.lean_static_issues[:3]))
        lines.append("")
    return "\n".join(lines).rstrip()


def _parse_optional_score(raw: object, *, field: str, source: str, idx: int) -> int | None:
    if raw is None:
        return None
    if isinstance(raw, bool) or not isinstance(raw, int) or not (1 <= raw <= 5):
        raise ValueError(
            f"{source}: rankings[{idx}].{field} must be an integer between 1 and 5."
        )
    return raw


def parse_scorecard(data: object, *, source: str) -> JudgeScorecard:
    """Validate and parse a raw JSON object into a JudgeScorecard."""
    if not isinstance(data, dict):
        raise ValueError(f"{source}: scorecard root must be a JSON object.")

    judge_raw = data.get("judge")
    if not isinstance(judge_raw, str) or not judge_raw.strip():
        raise ValueError(f"{source}: `judge` must be a non-empty string.")
    judge = judge_raw.strip()

    rankings_raw = data.get("rankings")
    if not isinstance(rankings_raw, list) or not rankings_raw:
        raise ValueError(f"{source}: `rankings` must be a non-empty list.")

    seen_slugs: set[str] = set()
    entries: list[JudgeEntry] = []
    for idx, item in enumerate(rankings_raw):
        if not isinstance(item, dict):
            raise ValueError(f"{source}: rankings[{idx}] must be a JSON object.")

        slug_raw = item.get("slug")
        if not isinstance(slug_raw, str) or not slug_raw.strip():
            raise ValueError(f"{source}: rankings[{idx}].slug must be a non-empty string.")
        slug = slug_raw.strip()
        if slug in seen_slugs:
            raise ValueError(f"{source}: duplicate slug `{slug}` in rankings.")
        seen_slugs.add(slug)

        rank_raw = item.get("rank")
        if isinstance(rank_raw, bool) or not isinstance(rank_raw, int) or rank_raw < 1:
            raise ValueError(f"{source}: rankings[{idx}].rank must be a positive integer.")

        stature = _parse_optional_score(item.get("stature"), field="stature", source=source, idx=idx)
        completeness = _parse_optional_score(
            item.get("completeness"), field="completeness", source=source, idx=idx
        )
        verification = _parse_optional_score(
            item.get("verification"), field="verification", source=source, idx=idx
        )

        next_action_raw = item.get("next_action", "")
        if next_action_raw is None:
            next_action = ""
        elif isinstance(next_action_raw, str):
            next_action = next_action_raw.strip().lower()
        else:
            raise ValueError(f"{source}: rankings[{idx}].next_action must be a string.")

        weakness_raw = item.get("weakness", "")
        if weakness_raw is None:
            weakness = ""
        elif isinstance(weakness_raw, str):
            weakness = " ".join(weakness_raw.split())
        else:
            raise ValueError(f"{source}: rankings[{idx}].weakness must be a string.")

        entries.append(
            JudgeEntry(
                slug=slug,
                rank=rank_raw,
                stature=stature,
                completeness=completeness,
                verification=verification,
                next_action=next_action,
                weakness=weakness,
            )
        )

    return JudgeScorecard(judge=judge, entries=tuple(entries))


def load_scorecard(path: Path) -> JudgeScorecard:
    if not path.is_file():
        raise ValueError(f"Scorecard file does not exist: {path}")
    try:
        raw_text = path.read_text(encoding="utf-8")
        data = json.loads(raw_text)
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"{path}: failed to load JSON scorecard: {exc}") from exc
    return parse_scorecard(data, source=str(path))


def _mean_or_none(values: Sequence[int]) -> float | None:
    if not values:
        return None
    return sum(values) / len(values)


def aggregate_scorecards(scorecards: Sequence[JudgeScorecard]) -> list[ConsensusRow]:
    """Aggregate one or more judge scorecards using Borda points and rank spread."""
    if not scorecards:
        raise ValueError("At least one judge scorecard is required.")

    seen_judges: set[str] = set()
    for sc in scorecards:
        if sc.judge in seen_judges:
            raise ValueError(f"Duplicate judge name `{sc.judge}` across scorecards.")
        seen_judges.add(sc.judge)

    pool_size = max(max(entry.rank for entry in sc.entries) for sc in scorecards)
    by_slug: dict[str, list[tuple[str, JudgeEntry]]] = collections.defaultdict(list)
    for sc in sorted(scorecards, key=lambda s: s.judge):
        for entry in sc.entries:
            by_slug[entry.slug].append((sc.judge, entry))

    rows: list[ConsensusRow] = []
    for slug, pairs in by_slug.items():
        ranks = [entry.rank for _, entry in pairs]
        borda_points = sum(pool_size + 1 - rank for rank in ranks)
        mean_rank = sum(ranks) / len(ranks)
        rank_spread = max(ranks) - min(ranks)

        statures = [entry.stature for _, entry in pairs if entry.stature is not None]
        completenesses = [
            entry.completeness for _, entry in pairs if entry.completeness is not None
        ]
        verifications = [
            entry.verification for _, entry in pairs if entry.verification is not None
        ]

        action_counts = collections.Counter(
            entry.next_action for _, entry in pairs if entry.next_action
        )
        modal_next_action = (
            sorted(action_counts.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
            if action_counts
            else ""
        )

        judge_ranks = {judge: entry.rank for judge, entry in pairs}
        weaknesses = tuple(entry.weakness for _, entry in pairs if entry.weakness)

        rows.append(
            ConsensusRow(
                slug=slug,
                borda_points=borda_points,
                mean_rank=mean_rank,
                rank_spread=rank_spread,
                judges_ranked=len(pairs),
                mean_stature=_mean_or_none(statures),
                mean_completeness=_mean_or_none(completenesses),
                mean_verification=_mean_or_none(verifications),
                modal_next_action=modal_next_action,
                judge_ranks=judge_ranks,
                weaknesses=weaknesses,
            )
        )

    rows.sort(key=lambda r: (-r.borda_points, r.mean_rank, r.slug))
    return rows


def _fmt_opt_float(val: float | None) -> str:
    return "-" if val is None else f"{val:.2f}"


def format_consensus_markdown(
    rows: Sequence[ConsensusRow],
    judges: Sequence[str],
) -> str:
    lines = [
        "# Cross-judge consensus ranking",
        "",
        f"- Judges ({len(judges)}): {', '.join(f'`{j}`' for j in sorted(judges))}",
        f"- Ranked results: {len(rows)}",
        "",
        "| Rank | Slug | Borda | Mean rank | Spread | Judges | Stature | Complete | Verify | Next action | Per-judge ranks |",
        "| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |",
    ]
    for pos, row in enumerate(rows, start=1):
        per_judge = ", ".join(f"{j}={r}" for j, r in row.judge_ranks.items())
        lines.append(
            f"| {pos} | `{row.slug}` | {row.borda_points} | {row.mean_rank:.2f} | "
            f"{row.rank_spread} | {row.judges_ranked} | {_fmt_opt_float(row.mean_stature)} | "
            f"{_fmt_opt_float(row.mean_completeness)} | {_fmt_opt_float(row.mean_verification)} | "
            f"{row.modal_next_action or '-'} | {per_judge} |"
        )
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Portfolio inventory, blind evaluation packet generator, and cross-judge aggregator."
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    inv = subparsers.add_parser("inventory", help="Print a deterministic portfolio inventory.")
    inv.add_argument("--root", type=Path, default=Path("."), help="Repository root directory.")
    inv.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown).",
    )

    pkt = subparsers.add_parser(
        "packet", help="Generate a neutral evaluation packet for human or cross-model review."
    )
    pkt.add_argument("--root", type=Path, default=Path("."), help="Repository root directory.")
    pkt.add_argument(
        "--blind",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Strip tier/status and deterministically shuffle order (default: --blind).",
    )
    pkt.add_argument(
        "--seed",
        type=int,
        default=0,
        help="Deterministic shuffle seed used in --blind mode (default: 0).",
    )
    pkt.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Maximum number of items to include in the packet.",
    )
    pkt.add_argument(
        "--only-unformalized",
        action="store_true",
        help="Include only results with no linked Lean files.",
    )
    pkt.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown).",
    )

    agg = subparsers.add_parser(
        "aggregate", help="Aggregate one or more judge scorecard JSON files."
    )
    agg.add_argument(
        "scorecards",
        nargs="+",
        type=Path,
        help="Path(s) to judge scorecard JSON files.",
    )
    agg.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown).",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "inventory":
        root = args.root.resolve()
        if not root.is_dir():
            print(f"Error: repository root does not exist: {root}", file=sys.stderr)
            return 2
        units = collect_portfolio(root)
        if args.format == "json":
            payload = {
                "root": str(root),
                "summary": inventory_summary(units),
                "results": [_unit_to_dict(u, blind=False) for u in units],
            }
            print(json.dumps(payload, indent=2))
        else:
            print(format_inventory_markdown(units))
        return 0

    if args.command == "packet":
        if args.limit is not None and args.limit <= 0:
            print("Error: --limit must be a positive integer.", file=sys.stderr)
            return 2
        root = args.root.resolve()
        if not root.is_dir():
            print(f"Error: repository root does not exist: {root}", file=sys.stderr)
            return 2
        units = collect_portfolio(root)
        items = build_packet_units(
            units,
            blind=args.blind,
            seed=args.seed,
            limit=args.limit,
            only_unformalized=args.only_unformalized,
        )
        if args.format == "json":
            payload = {
                "blind": args.blind,
                "seed": args.seed if args.blind else None,
                "only_unformalized": args.only_unformalized,
                "count": len(items),
                "rubric": RUBRIC_SPEC,
                "expected_schema": SCORECARD_SCHEMA_EXAMPLE,
                "items": [_unit_to_dict(u, blind=args.blind) for u in items],
            }
            print(json.dumps(payload, indent=2))
        else:
            print(format_packet_markdown(items, blind=args.blind, seed=args.seed))
        return 0

    if args.command == "aggregate":
        try:
            loaded = [load_scorecard(path) for path in args.scorecards]
            rows = aggregate_scorecards(loaded)
        except ValueError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2
        judges = sorted(sc.judge for sc in loaded)
        if args.format == "json":
            payload = {
                "judges": judges,
                "count": len(rows),
                "consensus": [dataclasses.asdict(r) for r in rows],
            }
            print(json.dumps(payload, indent=2))
        else:
            print(format_consensus_markdown(rows, judges))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
