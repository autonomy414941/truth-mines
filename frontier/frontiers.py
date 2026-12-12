"""Curated frontier catalog, alias deduplication, and drift detection."""
from __future__ import annotations

import concurrent.futures
import csv
import dataclasses
import datetime
import json
import os
import re
import threading
import time
import unicodedata
import urllib.parse
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Callable, Mapping, Sequence

from venues import (
    ALL_MATH_ARXIV_CATEGORIES,
    TRUTH_MINES_REPO_SLUG,
    TRUTH_MINES_ZENODO_CONCEPT_ID,
    VenueFetchResult,
    _fold_title_text as _venues_fold_text,
    fetch_arxiv_drift as _venues_fetch_arxiv_drift,
    fetch_datacite_registered_window as _venues_fetch_datacite_registered_window,
    fetch_formal_conjectures_open_prs as _venues_fetch_fc_open_prs,
    fetch_github_repo_drift_feed as _venues_fetch_github_repo_drift_feed,
    fetch_hexagon_drift as _venues_fetch_hexagon_drift,
    fetch_hexagon_drift_feed as _venues_fetch_hexagon_drift_feed,
    fetch_live_miners_drift_feed as _venues_fetch_live_miners_drift_feed,
    fetch_openalex_or_crossref_drift as _venues_fetch_openalex_or_crossref_drift,
    fetch_palomar_drift as _venues_fetch_palomar_drift,
    fetch_palomar_drift_feed as _venues_fetch_palomar_drift_feed,
    fetch_zenodo_drift as _venues_fetch_zenodo_drift,
    query_matches_text as _venues_query_matches_text,
)

CURATED_FIELDS = (
    "id",
    "title",
    "field",
    "tier",
    "status",
    "verification",
    "attention",
    "boundary",
    "evidence",
    "evidence_date",
    "verified_at",
    "source_url",
    "watch_query",
    "aliases",
)

PROBLEM_FIELDS = (
    "id",
    "title",
    "field",
    "tier",
    "status",
    "verification",
    "attention",
    "origin",
    "boundary",
    "evidence",
    "evidence_date",
    "verified_at",
    "source_url",
    "drift",
    "drift_hits",
    "drift_checked_at",
    "drift_note",
    "truth_mines_path",
)

CURATED_TIERS = ("millennium", "landmark", "frontier", "watch")
PROBLEM_TIERS = ("millennium", "landmark", "frontier", "watch", "catalog")
TIER_ORDER = {tier: idx for idx, tier in enumerate(PROBLEM_TIERS)}
STATUSES = ("open", "bounded", "claimed", "settled")
VERIFICATIONS = ("lean", "certificate", "paper", "unverified", "none")
ATTENTIONS = ("quiet", "active", "crowded", "ours", "dead_end")
DRIFT_STATES = ("current", "moved", "unchecked")

DATACITE_FEED_BOOTSTRAP_CURSOR = "2026-12-03T00:00:00Z"
DATACITE_FEED_OVERLAP = datetime.timedelta(hours=48)
ARXIV_REQUEST_PAUSE = 3.1
VENUE_CONSECUTIVE_FAILURE_LIMIT = 3
ARXIV_ATOM_NS = {"atom": "http://www.w3.org/2005/Atom"}
USER_AGENT = "truth-mines-frontier-map/2.0"
UPSTREAM_FC_URL = "https://github.com/google-deepmind/formal-conjectures"

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_ARXIV_URL_RE = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.|arxiv:)(\d{4}\.\d{4,5}|[a-z-]+(?:\.[a-z-]+)?/\d{7})(?:v\d+)?(?:\.pdf)?",
    re.I,
)
_DOI_RE = re.compile(r"(?:https?://(?:dx\.)?doi\.org/|doi:)?(10\.\d{4,9}/[^\s?#\]]+)", re.I)
_PALOMAR_ID_RE = re.compile(r"\b(PALOMAR-\d{4}-\d{2}-\d{2}-\d+)\b", re.I)
_DRIFT_NOTE_RE = re.compile(r"^(\d{4}-\d{2}-\d{2}):\s*(.*?)\s*\[(https?://[^\]]+)\]$")
_VENUE_SEVERITY = {"ok": 0, "fallback_ok": 1, "rate_limited": 2, "error": 3}
_HEALTHY_COVERAGE_STATUSES = frozenset({"ok", "fallback_ok"})
_SELF_REPO_SLUG_RE = re.compile(
    rf"{re.escape(TRUTH_MINES_REPO_SLUG)}(?:/|\.git\b|[?#]|$)",
    re.I,
)
_SELF_ZENODO_DOI_RE = re.compile(
    rf"(?:10\.5281/zenodo\.|zenodo\.org/records?/){re.escape(TRUTH_MINES_ZENODO_CONCEPT_ID)}(?![0-9])",
    re.I,
)
_OMNIBUS_MILLENNIUM_PLURAL_RE = re.compile(r"\bmillennium\s+(?:prize\s+)?problems\b", re.I)
_OMNIBUS_CLAIM_WORD_RE = re.compile(
    r"\b(?:solutions?|proofs?|resolved|resolution|definitive|solved)\b",
    re.I,
)
_OMNIBUS_TITLE_RE = re.compile(
    r"\b(?:(?:all\s+)?(?:seven|7|six|6)\s+millennium|totality\s+theorem|theory\s+of\s+everything)\b",
    re.I,
)
_ERDOS_SLUG_NUM_RE = re.compile(r"\berdos[-_]?(\d{1,4})\b", re.I)
_ERDOS_TITLE_NUM_RE = re.compile(r"\berdos\s+problems?\s*(?:#\s*)?(\d{1,4})\b", re.I)
_ERDOS_HIT_SPAN_RE = re.compile(
    r"\berdos(?:\s+problems?)?\s*#\s*\d{1,4}(?:\s*(?:,|and|&|/)\s*#?\s*\d{1,4})*"
    r"|\berdos\s+problems?\s+\d{1,4}(?:\s*(?:,|and|&|/)\s*#?\s*\d{1,4})*",
    re.I,
)


@dataclasses.dataclass(frozen=True)
class CuratedProblem:
    id: str
    title: str
    field: str
    tier: str
    status: str
    verification: str
    attention: str
    boundary: str
    evidence: str
    evidence_date: str
    verified_at: str
    source_url: str
    watch_query: str
    aliases: tuple[str, ...]

    def to_curated_dict(self) -> dict[str, str]:
        return {
            "id": self.id,
            "title": self.title,
            "field": self.field,
            "tier": self.tier,
            "status": self.status,
            "verification": self.verification,
            "attention": self.attention,
            "boundary": self.boundary,
            "evidence": self.evidence,
            "evidence_date": self.evidence_date,
            "verified_at": self.verified_at,
            "source_url": self.source_url,
            "watch_query": self.watch_query,
            "aliases": "; ".join(self.aliases),
        }


@dataclasses.dataclass(frozen=True)
class AliasIndex:
    exact: Mapping[str, CuratedProblem]
    lower: Mapping[str, CuratedProblem]
    stripped_exact: Mapping[str, CuratedProblem]
    stripped_lower: Mapping[str, CuratedProblem]


@dataclasses.dataclass(frozen=True)
class DriftHit:
    venue: str
    title: str
    url: str
    date: str
    extra_urls: tuple[str, ...] = ()
    bypass_date_gate: bool = False
    checked_at: str = ""
    concept_doi: str = ""


def _clean_text(value: object) -> str:
    return re.sub(r"\s+", " ", str(value or "")).strip()


def _strip_guillemets(value: str) -> str:
    return value.replace("«", "").replace("»", "").strip()


def parse_semicolon_tokens(raw: str) -> tuple[str, ...]:
    text = str(raw or "")
    tokens: list[str] = []
    quoted = False
    start = 0
    for index, char in enumerate(text):
        if char == '"':
            quoted = not quoted
        elif char == ";" and not quoted:
            tokens.append(_clean_text(text[start:index]))
            start = index + 1
    tokens.append(_clean_text(text[start:]))
    return tuple(dict.fromkeys(tok for tok in tokens if tok))


def format_drift_note(date: str, title: str, url: str) -> str:
    clean_date = _valid_iso_date_prefix(date)
    clean_title = _clean_text(title)
    clean_url = str(url or "").strip()
    if not clean_url:
        return ""
    if clean_date and clean_title:
        return f"{clean_date}: {clean_title} [{clean_url}]"
    if clean_date:
        return f"{clean_date}: {clean_url} [{clean_url}]"
    return f"{clean_title or clean_url} [{clean_url}]"


def parse_drift_note(note: str) -> tuple[str, str, str]:
    cleaned = _clean_text(note)
    if not cleaned:
        return ("", "", "")
    match = _DRIFT_NOTE_RE.match(cleaned)
    if match:
        return (match.group(1), match.group(2).strip(), match.group(3).strip())
    return ("", cleaned, "")


def _validate_iso_date(value: str, field_name: str, row_id: str) -> str:
    cleaned = _clean_text(value)
    if not _ISO_DATE_RE.match(cleaned):
        raise ValueError(f"Invalid ISO date for {field_name} in row {row_id!r}: {value!r}")
    try:
        datetime.date.fromisoformat(cleaned)
    except ValueError as exc:
        raise ValueError(f"Invalid calendar date for {field_name} in row {row_id!r}: {value!r}") from exc
    return cleaned


def _validate_https_url(value: str, field_name: str, row_id: str, *, required: bool) -> str:
    cleaned = str(value or "").strip()
    if not cleaned:
        if required:
            raise ValueError(f"Missing required URL for {field_name} in row {row_id!r}")
        return ""
    if any(ch.isspace() for ch in cleaned):
        raise ValueError(f"Whitespace in {field_name} in row {row_id!r}: {value!r}")
    parsed = urllib.parse.urlparse(cleaned)
    if parsed.scheme != "https" or not parsed.netloc:
        raise ValueError(f"{field_name} must be an https:// URL in row {row_id!r}: {value!r}")
    return cleaned


def _validate_enum(value: str, allowed: Sequence[str], field_name: str, row_id: str) -> str:
    cleaned = _clean_text(value)
    if cleaned not in allowed:
        raise ValueError(
            f"Invalid {field_name} in row {row_id!r}: {value!r} (expected one of {', '.join(allowed)})"
        )
    return cleaned


def _read_strict_csv(path: Path, expected_fields: Sequence[str]) -> list[dict[str, str]]:
    path = Path(path)
    if not path.is_file():
        raise ValueError(f"Curated CSV file not found: {path}")
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != list(expected_fields):
            raise ValueError(
                f"Unexpected header in {path.name}: got {reader.fieldnames!r}, expected {list(expected_fields)!r}"
            )
        rows: list[dict[str, str]] = []
        for idx, row in enumerate(reader, start=2):
            if None in row or any(v is None for v in row.values()):
                raise ValueError(f"Malformed column count in {path.name} at line {idx}")
            rows.append(row)
        return rows


def load_curated_problems(path: Path) -> list[CuratedProblem]:
    """Parse and strictly validate curated frontier/curated.csv."""
    raw_rows = _read_strict_csv(path, CURATED_FIELDS)
    entries: list[CuratedProblem] = []
    seen_ids: set[str] = set()
    for idx, row in enumerate(raw_rows, start=2):
        row_id = _clean_text(row["id"])
        if not row_id:
            raise ValueError(f"Empty id at line {idx} in {Path(path).name}")
        norm_id = row_id.lower()
        if norm_id in seen_ids:
            raise ValueError(f"Duplicate id {row_id!r} in {Path(path).name}")
        seen_ids.add(norm_id)

        title = _clean_text(row["title"])
        boundary = _clean_text(row["boundary"])
        evidence = _clean_text(row["evidence"])
        for label, text in (("title", title), ("boundary", boundary), ("evidence", evidence)):
            if not text:
                raise ValueError(f"Missing required {label} in row {row_id!r}")

        field = _clean_text(row["field"])
        if field not in ALL_MATH_ARXIV_CATEGORIES:
            raise ValueError(f"Invalid canonical math.* field in row {row_id!r}: {row['field']!r}")

        tier = _validate_enum(row["tier"], CURATED_TIERS, "tier", row_id)
        status = _validate_enum(row["status"], STATUSES, "status", row_id)
        verification = _validate_enum(row["verification"], VERIFICATIONS, "verification", row_id)
        attention = _validate_enum(row["attention"], ATTENTIONS, "attention", row_id)
        evidence_date = _validate_iso_date(row["evidence_date"], "evidence_date", row_id)
        verified_at = _validate_iso_date(row["verified_at"], "verified_at", row_id)
        if verified_at < evidence_date:
            raise ValueError(
                f"verified_at ({verified_at}) cannot precede evidence_date ({evidence_date}) in row {row_id!r}"
            )
        source_url = _validate_https_url(
            row["source_url"],
            "source_url",
            row_id,
            required=(attention != "dead_end"),
        )
        watch_query = _clean_text(row["watch_query"])
        aliases = parse_semicolon_tokens(row["aliases"])

        entries.append(
            CuratedProblem(
                id=row_id,
                title=title,
                field=field,
                tier=tier,
                status=status,
                verification=verification,
                attention=attention,
                boundary=boundary,
                evidence=evidence,
                evidence_date=evidence_date,
                verified_at=verified_at,
                source_url=source_url,
                watch_query=watch_query,
                aliases=aliases,
            )
        )
    return entries


def build_alias_index(entries: Sequence[CuratedProblem]) -> AliasIndex:
    """Index every curated id and alias for deterministic cross-registry deduplication."""
    exact: dict[str, CuratedProblem] = {}
    lower: dict[str, CuratedProblem] = {}
    stripped_exact: dict[str, CuratedProblem] = {}
    stripped_lower: dict[str, CuratedProblem] = {}

    for entry in entries:
        for raw_key in (entry.id,) + entry.aliases:
            norm = _clean_text(raw_key)
            if not norm:
                continue
            exact.setdefault(norm, entry)
            lower.setdefault(norm.lower(), entry)
            stripped = _strip_guillemets(norm)
            if stripped:
                stripped_exact.setdefault(stripped, entry)
                stripped_lower.setdefault(stripped.lower(), entry)

    return AliasIndex(
        exact=exact,
        lower=lower,
        stripped_exact=stripped_exact,
        stripped_lower=stripped_lower,
    )


def lookup_curated_by_alias(index: AliasIndex | None, *keys: str) -> CuratedProblem | None:
    """Resolve a curated entry matching any candidate key or alias."""
    if index is None:
        return None
    for raw_key in keys:
        norm = _clean_text(raw_key)
        if not norm:
            continue
        matched = index.exact.get(norm) or index.lower.get(norm.lower())
        if matched is None:
            stripped = _strip_guillemets(norm)
            matched = index.stripped_exact.get(stripped) or index.stripped_lower.get(stripped.lower())
        if matched is not None:
            return matched
    return None


def _write_csv_atomic(path: Path, fieldnames: Sequence[str], rows: Sequence[Mapping[str, object]]) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    try:
        with tmp.open("w", newline="", encoding="utf-8") as handle:
            writer = csv.DictWriter(handle, list(fieldnames), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink()


def write_problems_csv(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    """Atomically write frontier/data/problems.csv."""
    _write_csv_atomic(path, PROBLEM_FIELDS, rows)


def write_json_atomic(path: Path, payload: object) -> None:
    """Atomically write deterministic indented JSON with sorted keys."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    content = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    try:
        tmp.write_text(content, encoding="utf-8")
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink()


def validate_problem_row(row: Mapping[str, str], line_no: int = 0) -> list[str]:
    """Validate one row of data/problems.csv and return any schema errors."""
    errors: list[str] = []
    loc = f"line {line_no}" if line_no else row.get("id", "?")
    row_id = _clean_text(row.get("id"))
    if not row_id:
        errors.append(f"Empty problem id at {loc}")
    if not _clean_text(row.get("title")):
        errors.append(f"Empty title for problem {row_id!r}")
    field = _clean_text(row.get("field"))
    if field and field not in ALL_MATH_ARXIV_CATEGORIES:
        errors.append(f"Invalid field {field!r} for problem {row_id!r}")
    tier = _clean_text(row.get("tier"))
    if tier not in PROBLEM_TIERS:
        errors.append(f"Invalid tier {row.get('tier')!r} for problem {row_id!r}")
    if _clean_text(row.get("status")) not in STATUSES:
        errors.append(f"Invalid status {row.get('status')!r} for problem {row_id!r}")
    if _clean_text(row.get("verification")) not in VERIFICATIONS:
        errors.append(f"Invalid verification {row.get('verification')!r} for problem {row_id!r}")
    if _clean_text(row.get("attention")) not in ATTENTIONS:
        errors.append(f"Invalid attention {row.get('attention')!r} for problem {row_id!r}")
    evidence_date = _clean_text(row.get("evidence_date"))
    verified_at = _clean_text(row.get("verified_at"))
    ev_valid = False
    va_valid = False
    if evidence_date:
        try:
            _validate_iso_date(evidence_date, "evidence_date", row_id)
            ev_valid = True
        except ValueError as exc:
            errors.append(str(exc))
    elif tier in CURATED_TIERS:
        errors.append(f"Missing evidence_date for curated problem {row_id!r}")
    if verified_at:
        try:
            _validate_iso_date(verified_at, "verified_at", row_id)
            va_valid = True
        except ValueError as exc:
            errors.append(str(exc))
    elif tier in CURATED_TIERS:
        errors.append(f"Missing verified_at for curated problem {row_id!r}")
    if ev_valid and va_valid and verified_at < evidence_date:
        errors.append(
            f"verified_at ({verified_at}) cannot precede evidence_date ({evidence_date}) for problem {row_id!r}"
        )
    if _clean_text(row.get("drift")) not in DRIFT_STATES:
        errors.append(f"Invalid drift {row.get('drift')!r} for problem {row_id!r}")
    try:
        hits = int(row.get("drift_hits") or 0)
        if hits < 0:
            raise ValueError
    except ValueError:
        errors.append(f"Invalid drift_hits {row.get('drift_hits')!r} for problem {row_id!r}")
    tm_path = _clean_text(row.get("truth_mines_path"))
    if tm_path.startswith("/") or "/home/" in tm_path:
        errors.append(f"Absolute path leaked in truth_mines_path for {row_id!r}: {tm_path!r}")
    return errors


def _canonical_url(url: str) -> str:
    cleaned = str(url or "").strip()
    if not cleaned:
        return ""
    parsed = urllib.parse.urlparse(cleaned)
    if not parsed.scheme or not parsed.netloc:
        return cleaned.rstrip("/").lower()
    scheme = "https" if parsed.scheme.lower() in ("http", "https") else parsed.scheme.lower()
    host = parsed.netloc.lower()
    if host == "dx.doi.org":
        host = "doi.org"
    path = parsed.path.rstrip("/")
    query = f"?{parsed.query}" if parsed.query else ""
    return f"{scheme}://{host}{path}{query}"


def _extract_arxiv_id(text: str) -> str:
    match = _ARXIV_URL_RE.search(str(text or ""))
    return match.group(1).lower() if match else ""


def _extract_doi(text: str) -> str:
    match = _DOI_RE.search(str(text or ""))
    if not match:
        return ""
    return match.group(1).rstrip(".,;)").lower()


def _extract_palomar_id(text: str) -> str:
    match = _PALOMAR_ID_RE.search(str(text or ""))
    return match.group(1).upper() if match else ""


def _url_identities(urls: Sequence[str]) -> tuple[set[str], set[str], set[str], set[str]]:
    canon_urls: set[str] = set()
    arxiv_ids: set[str] = set()
    dois: set[str] = set()
    palomar_ids: set[str] = set()
    for raw in urls:
        if not raw:
            continue
        cu = _canonical_url(raw)
        if cu:
            canon_urls.add(cu)
        aid = _extract_arxiv_id(raw)
        if aid:
            arxiv_ids.add(aid)
        doi = _extract_doi(raw)
        if doi:
            dois.add(doi)
        pid = _extract_palomar_id(raw)
        if pid:
            palomar_ids.add(pid)
    return canon_urls, arxiv_ids, dois, palomar_ids


def is_self_repo_url(url: str) -> bool:
    """Return True when a URL or DOI points to the Truth Mines repository or its Zenodo archive."""
    cleaned = _clean_text(url)
    if not cleaned:
        return False
    return bool(_SELF_REPO_SLUG_RE.search(cleaned) or _SELF_ZENODO_DOI_RE.search(cleaned))


def is_omnibus_noise_hit(hit: DriftHit) -> bool:
    """Return True for unmistakable omnibus or multi-Millennium crank titles."""
    if hit.venue == "flips":
        return False
    title = _clean_text(hit.title)
    if not title:
        return False
    if _OMNIBUS_MILLENNIUM_PLURAL_RE.search(title) and _OMNIBUS_CLAIM_WORD_RE.search(title):
        return True
    return bool(_OMNIBUS_TITLE_RE.search(title))


def _fold_ascii(text: str) -> str:
    nfkd = unicodedata.normalize("NFKD", _clean_text(text))
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch)).lower()


def _entry_erdos_numbers(entry: CuratedProblem) -> frozenset[str]:
    nums: set[str] = set()
    for token in (entry.id, *entry.aliases):
        for match in _ERDOS_SLUG_NUM_RE.finditer(_fold_ascii(token)):
            nums.add(str(int(match.group(1))))
    for match in _ERDOS_TITLE_NUM_RE.finditer(_fold_ascii(entry.title)):
        nums.add(str(int(match.group(1))))
    return frozenset(nums)


def _hit_erdos_numbers(title: str) -> frozenset[str]:
    folded = _fold_ascii(title)
    if "erdos" not in folded:
        return frozenset()
    nums: set[str] = set()
    for span in _ERDOS_HIT_SPAN_RE.finditer(folded):
        for num in re.findall(r"\b\d{1,4}\b", span.group(0)):
            nums.add(str(int(num)))
    return frozenset(nums)


def is_mismatched_erdos_number_hit(hit: DriftHit, entry: CuratedProblem) -> bool:
    """Return True when a hit names only different Erdos problem number(s) than the entry."""
    if hit.venue == "flips":
        return False
    target_nums = _entry_erdos_numbers(entry)
    if not target_nums:
        return False
    hit_nums = _hit_erdos_numbers(hit.title)
    return bool(hit_nums) and target_nums.isdisjoint(hit_nums)


_FC_ARXIV_ALIAS_RE = re.compile(r"^arxiv\.(\d{4}\.\d{4,5})\.", re.I)
_FC_MO_ALIAS_RE = re.compile(r"^mathoverflow(\d+)\.", re.I)
_FC_GREEN_ALIAS_RE = re.compile(r"^green(\d+)\.", re.I)
_FC_GENERIC_STEMS = frozenset({"arxiv", "erdos", "green", "mathoverflow", "open", "problem", "wikipedia"})


def _entry_fc_match_keys(
    entry: CuratedProblem,
) -> tuple[frozenset[str], frozenset[str], frozenset[str], frozenset[str], frozenset[str]]:
    """Return (erdos_nums, arxiv_ids, mo_nums, green_nums, lean_stems) for matching formal-conjectures PRs."""
    erdos_nums = _entry_erdos_numbers(entry)
    arxiv_ids: set[str] = set()
    mo_nums: set[str] = set()
    green_nums: set[str] = set()
    lean_stems: set[str] = set()

    for raw_alias in entry.aliases:
        cleaned = _strip_guillemets(_clean_text(raw_alias))
        if not cleaned or "." not in cleaned:
            continue
        m_arxiv = _FC_ARXIV_ALIAS_RE.match(cleaned)
        if m_arxiv:
            arxiv_ids.add(m_arxiv.group(1).lower())
            continue
        m_mo = _FC_MO_ALIAS_RE.match(cleaned)
        if m_mo:
            mo_nums.add(str(int(m_mo.group(1))))
            continue
        m_green = _FC_GREEN_ALIAS_RE.match(cleaned)
        if m_green:
            green_nums.add(str(int(m_green.group(1))))
            continue
        head = cleaned.split(".", 1)[0].lower()
        if re.fullmatch(r"erdos\d+", head):
            continue
        if len(head) >= 5 and head not in _FC_GENERIC_STEMS and re.fullmatch(r"[a-z][a-z0-9_]+", head):
            lean_stems.add(head)

    return (
        erdos_nums,
        frozenset(arxiv_ids),
        frozenset(mo_nums),
        frozenset(green_nums),
        frozenset(lean_stems),
    )


def match_formal_conjectures_prs(
    entry: CuratedProblem,
    open_prs: Sequence[Mapping[str, object]],
) -> list[DriftHit]:
    """Match open google-deepmind/formal-conjectures PRs against a curated problem."""
    if not open_prs:
        return []
    erdos_nums, arxiv_ids, mo_nums, green_nums, lean_stems = _entry_fc_match_keys(entry)
    if not (erdos_nums or arxiv_ids or mo_nums or green_nums or lean_stems):
        return []

    hits: list[DriftHit] = []
    for pr in open_prs:
        if not isinstance(pr, Mapping):
            continue
        url = str(pr.get("url") or "").strip()
        title = _clean_text(pr.get("title"))
        date = _valid_iso_date_prefix(pr.get("date"))
        raw_paths = pr.get("paths") or ()
        paths = [str(p).strip() for p in raw_paths if str(p).strip()] if isinstance(raw_paths, (list, tuple)) else []
        if not url or not title or not date:
            continue

        matched = False
        lower_paths = [p.lower() for p in paths]
        folded_title = _fold_ascii(title)

        if erdos_nums:
            for num in erdos_nums:
                if any(p.endswith(f"/erdosproblems/{num}.lean") for p in lower_paths):
                    matched = True
                    break
            if not matched:
                pr_erdos = _hit_erdos_numbers(title)
                if pr_erdos and not erdos_nums.isdisjoint(pr_erdos):
                    matched = True

        if not matched and arxiv_ids:
            for aid in arxiv_ids:
                if any(f"/arxiv/{aid}" in p for p in lower_paths) or aid in folded_title:
                    matched = True
                    break

        if not matched and mo_nums:
            for num in mo_nums:
                if any(p.endswith(f"/mathoverflow/{num}.lean") for p in lower_paths):
                    matched = True
                    break

        if not matched and green_nums:
            for num in green_nums:
                if any(p.endswith(f"/greensopenproblems/{num}.lean") for p in lower_paths):
                    matched = True
                    break

        if not matched and lean_stems:
            for path in lower_paths:
                if not path.endswith(".lean"):
                    continue
                stem = Path(path).stem.lower()
                if stem in lean_stems or any(stem == f"{s}conjecture" for s in lean_stems):
                    matched = True
                    break

        if not matched:
            continue

        raw_num = pr.get("number")
        pr_label = f"Formal Conjectures PR #{raw_num}: {title}" if raw_num is not None else title
        hits.append(
            DriftHit(
                venue="formal_conjectures_pr",
                title=pr_label,
                url=url,
                date=date,
            )
        )
    return hits


def _is_self_hit(hit: DriftHit, primary_source_url: str) -> bool:
    hit_urls = (hit.url,) + hit.extra_urls
    if hit.concept_doi:
        hit_urls += (f"https://doi.org/{hit.concept_doi}",)
    if any(is_self_repo_url(u) for u in hit_urls):
        return True
    p_urls, p_arxiv, p_dois, p_palomar = _url_identities((primary_source_url,))
    h_urls, h_arxiv, h_dois, h_palomar = _url_identities(hit_urls)
    return bool((p_urls & h_urls) or (p_arxiv & h_arxiv) or (p_dois & h_dois) or (p_palomar & h_palomar))


def _hit_dedupe_key(hit: DriftHit) -> str:
    if hit.concept_doi:
        return f"doi:{hit.concept_doi}"
    all_urls = (hit.url,) + hit.extra_urls
    for raw in all_urls:
        aid = _extract_arxiv_id(raw)
        if aid:
            return f"arxiv:{aid}"
    for raw in all_urls:
        doi = _extract_doi(raw)
        if doi:
            return f"doi:{doi}"
    for raw in all_urls:
        pid = _extract_palomar_id(raw)
        if pid:
            return f"palomar:{pid}"
    cu = _canonical_url(hit.url)
    return f"url:{cu}" if cu else f"title:{hit.title.lower()}:{hit.date}"


def _valid_iso_date_prefix(raw: object) -> str:
    candidate = str(raw or "").strip()[:10]
    if not _ISO_DATE_RE.match(candidate):
        return ""
    try:
        datetime.date.fromisoformat(candidate)
    except ValueError:
        return ""
    return candidate


def parse_openalex_works(payload: Mapping[str, object]) -> list[DriftHit]:
    """Parse an OpenAlex Works API JSON payload into candidate DriftHit entries."""
    hits: list[DriftHit] = []
    results = payload.get("results") if isinstance(payload, Mapping) else ()
    if not isinstance(results, list):
        return hits
    for work in results:
        if not isinstance(work, Mapping):
            continue
        primary = work.get("primary_location")
        if not isinstance(primary, Mapping):
            primary = {}
        ids_map = work.get("ids")
        if not isinstance(ids_map, Mapping):
            ids_map = {}

        work_id = str(work.get("id") or "").strip()
        doi = str(work.get("doi") or "").strip()
        landing = str(primary.get("landing_page_url") or "").strip()
        pdf_url = str(primary.get("pdf_url") or "").strip()
        arxiv_ref = str(ids_map.get("arxiv") or "").strip()

        url = doi or landing or work_id
        if not url:
            continue
        title = _clean_text(work.get("display_name") or work_id or url)
        pub_date = _valid_iso_date_prefix(work.get("publication_date"))
        extra = tuple(dict.fromkeys(u for u in (work_id, doi, landing, pdf_url, arxiv_ref) if u and u != url))
        hits.append(DriftHit(venue="openalex", title=title, url=url, date=pub_date, extra_urls=extra))
    return hits


def parse_arxiv_atom(xml_text: str) -> list[DriftHit]:
    """Parse an arXiv Atom XML response into candidate DriftHit entries."""
    root = ET.fromstring(xml_text)
    hits: list[DriftHit] = []
    for entry in root.findall("atom:entry", ARXIV_ATOM_NS):
        raw_id = (entry.findtext("atom:id", "", ARXIV_ATOM_NS) or "").strip()
        if not raw_id:
            continue
        arxiv_id = _extract_arxiv_id(raw_id)
        url = f"https://arxiv.org/abs/{arxiv_id}" if arxiv_id else raw_id
        title = _clean_text(entry.findtext("atom:title", "", ARXIV_ATOM_NS)) or url
        published = _valid_iso_date_prefix(
            entry.findtext("atom:published", "", ARXIV_ATOM_NS)
            or entry.findtext("atom:updated", "", ARXIV_ATOM_NS)
        )
        links = [raw_id]
        for link_el in entry.findall("atom:link", ARXIV_ATOM_NS):
            href = (link_el.attrib.get("href") or "").strip()
            if href:
                links.append(href)
        extra = tuple(dict.fromkeys(u for u in links if u and u != url))
        hits.append(DriftHit(venue="arxiv", title=title, url=url, date=published, extra_urls=extra))
    return hits


def _items_to_drift_hits(items: Sequence[Mapping[str, object] | DriftHit]) -> list[DriftHit]:
    hits: list[DriftHit] = []
    for item in items:
        if isinstance(item, DriftHit):
            hits.append(item)
            continue
        if not isinstance(item, Mapping):
            continue
        url = str(item.get("url") or "").strip()
        if not url:
            continue
        raw_extra = item.get("extra_urls") or ()
        extra = tuple(str(u).strip() for u in raw_extra if str(u).strip()) if isinstance(raw_extra, (list, tuple)) else ()
        hits.append(
            DriftHit(
                venue=str(item.get("venue") or "").strip() or "external",
                title=_clean_text(item.get("title") or url),
                url=url,
                date=_valid_iso_date_prefix(item.get("date")),
                extra_urls=extra,
                checked_at=_clean_text(item.get("checked_at")),
            )
        )
    return hits


def fetch_openalex_drift(
    query: str,
    latest_date: str,
    *,
    api_key: str | None = None,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    res = _venues_fetch_openalex_or_crossref_drift(
        query, latest_date, api_key=api_key, http_get=http_get, timeout=timeout
    )
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"OpenAlex/Crossref failed ({res.status})")
    return _items_to_drift_hits(res.items)


def fetch_arxiv_drift(
    query: str,
    latest_date: str,
    *,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    res = _venues_fetch_arxiv_drift(query, latest_date, http_get=http_get, timeout=timeout)
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"arXiv drift failed ({res.status})")
    return _items_to_drift_hits(res.items)


def fetch_zenodo_drift(
    query: str,
    latest_date: str,
    *,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    res = _venues_fetch_zenodo_drift(query, latest_date, http_get=http_get, timeout=timeout)
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"Zenodo drift failed ({res.status})")
    return _items_to_drift_hits(res.items)


def fetch_hexagon_drift(
    query: str,
    latest_date: str,
    *,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    res = _venues_fetch_hexagon_drift(query, latest_date, http_get=http_get, timeout=timeout)
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"HexagonMath drift failed ({res.status})")
    return _items_to_drift_hits(res.items)


def fetch_palomar_drift(
    query: str,
    latest_date: str,
    *,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    res = _venues_fetch_palomar_drift(query, latest_date, http_get=http_get, timeout=timeout)
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"Palomar drift failed ({res.status})")
    return _items_to_drift_hits(res.items)


def _collect_local_hits(
    entry: CuratedProblem,
    mentions_rows: Sequence[Mapping[str, str]],
    flips_rows: Sequence[Mapping[str, str]],
    snapshot_date: str,
    fallback_date: str,
) -> list[DriftHit]:
    hits: list[DriftHit] = []
    phrases = [_venues_fold_text(p.strip('"')) for p in parse_semicolon_tokens(entry.watch_query) if p.strip('"')]
    phrases = [p for p in phrases if p]
    target_lower = {t.lower() for t in entry.aliases}
    target_stripped_lower = {_strip_guillemets(t).lower() for t in entry.aliases}

    for row in mentions_rows:
        date_str = _valid_iso_date_prefix(row.get("date"))
        if not date_str or date_str <= entry.evidence_date:
            continue
        link = str(row.get("link") or "").strip()
        if not link:
            continue
        key_text = _clean_text(row.get("key")).lower()
        key_folded = _venues_fold_text(key_text)
        title_folded = _venues_fold_text(row.get("title") or "")
        matched_phrase = any(phrase in key_folded or phrase in title_folded for phrase in phrases)
        matched_target = bool(key_text and (key_text in target_lower or _strip_guillemets(key_text) in target_stripped_lower))
        if not (matched_phrase or matched_target):
            continue
        hits.append(
            DriftHit(
                venue="mentions",
                title=_clean_text(row.get("title")) or link,
                url=link,
                date=date_str,
                checked_at=_clean_text(row.get("checked_at")),
            )
        )

    if entry.aliases:
        flip_date = _valid_iso_date_prefix(snapshot_date) or fallback_date
        flip_checked_at = f"{flip_date}T00:00:00Z" if flip_date else ""
        for row in flips_rows:
            decl = _clean_text(row.get("declaration"))
            if not decl:
                continue
            if decl.lower() not in target_lower and _strip_guillemets(decl).lower() not in target_stripped_lower:
                continue
            proof = _clean_text(row.get("proof")) or "Formal Conjectures"
            link = str(row.get("link") or "").strip() or UPSTREAM_FC_URL
            hits.append(
                DriftHit(
                    venue="flips",
                    title=f"Formal Conjectures flipped {decl} to solved ({proof})",
                    url=link,
                    date=flip_date,
                    bypass_date_gate=True,
                    checked_at=flip_checked_at,
                )
            )
    return hits


def _drift_hit_priority(hit: DriftHit) -> tuple[bool, str, str, str]:
    doi = _extract_doi(hit.url) if hit.concept_doi else ""
    is_version = bool(doi and doi != hit.concept_doi)
    return is_version, hit.date, hit.title, hit.url


def _filter_and_dedupe_hits(hits: Sequence[DriftHit], entry: CuratedProblem) -> list[DriftHit]:
    by_key: dict[str, DriftHit] = {}
    for hit in hits:
        if not hit.url:
            continue
        if _is_self_hit(hit, entry.source_url):
            continue
        if is_omnibus_noise_hit(hit):
            continue
        if is_mismatched_erdos_number_hit(hit, entry):
            continue
        if not hit.bypass_date_gate:
            date_str = _valid_iso_date_prefix(hit.date)
            if not date_str or date_str <= entry.evidence_date:
                continue
            if date_str != hit.date:
                hit = dataclasses.replace(hit, date=date_str)
        dedupe_key = _hit_dedupe_key(hit)
        existing = by_key.get(dedupe_key)
        if existing is None or _drift_hit_priority(hit) > _drift_hit_priority(existing):
            by_key[dedupe_key] = hit
    return sorted(by_key.values(), key=lambda h: (h.date, h.title, h.url), reverse=True)


def _with_datacite_concept(hit: DriftHit, concepts_by_doi: Mapping[str, str]) -> DriftHit:
    if hit.concept_doi or not concepts_by_doi:
        return hit
    concept = concepts_by_doi.get(_extract_doi(hit.url))
    return dataclasses.replace(hit, concept_doi=concept) if concept else hit


def _suppress_omnibus_fanout(
    hits_by_id: dict[str, list[DriftHit]],
    entries_by_id: Mapping[str, CuratedProblem],
) -> dict[str, list[DriftHit]]:
    """Suppress non-flip hits whose dedupe key fans out across >=3 problems or >=2 millennium problems."""
    problem_ids_by_key: dict[str, set[str]] = {}
    millennium_ids_by_key: dict[str, set[str]] = {}
    for entry_id, hits in hits_by_id.items():
        entry = entries_by_id.get(entry_id)
        is_millennium = entry is not None and entry.tier == "millennium"
        for hit in hits:
            if hit.venue == "flips":
                continue
            key = _hit_dedupe_key(hit)
            problem_ids_by_key.setdefault(key, set()).add(entry_id)
            if is_millennium:
                millennium_ids_by_key.setdefault(key, set()).add(entry_id)

    suppressed_keys = {
        key
        for key, pids in problem_ids_by_key.items()
        if len(pids) >= 3 or len(millennium_ids_by_key.get(key, ())) >= 2
    }
    if not suppressed_keys:
        return {entry_id: list(hits) for entry_id, hits in hits_by_id.items()}

    return {
        entry_id: [
            hit
            for hit in hits
            if hit.venue == "flips" or _hit_dedupe_key(hit) not in suppressed_keys
        ]
        for entry_id, hits in hits_by_id.items()
    }


def _blank_drift_state() -> dict[str, str]:
    return {
        "drift": "unchecked",
        "drift_hits": "0",
        "drift_checked_at": "",
        "drift_note": "",
    }


def _extract_valid_prior(prior: Mapping[str, str] | None, entry: CuratedProblem) -> dict[str, str]:
    blank = _blank_drift_state()
    if not prior:
        return blank
    status = _clean_text(prior.get("drift"))
    if status not in DRIFT_STATES:
        return blank
    prior_note = _clean_text(prior.get("drift_note"))
    prior_hit_date, _, _ = parse_drift_note(prior_note)
    prior_checked_at = _clean_text(prior.get("drift_checked_at"))
    prior_checked_date = _valid_iso_date_prefix(prior_checked_at)
    if prior_checked_date and entry.evidence_date > prior_checked_date:
        return blank
    if prior_hit_date and entry.evidence_date >= prior_hit_date:
        if prior_checked_date:
            return {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": prior_checked_at,
                "drift_note": "",
            }
        return blank
    try:
        hits_int = max(0, int(prior.get("drift_hits") or 0))
    except ValueError:
        hits_int = 0
    return {
        "drift": status,
        "drift_hits": str(hits_int),
        "drift_checked_at": prior_checked_at,
        "drift_note": prior_note,
    }


def _prior_as_hit(prior_state: Mapping[str, str]) -> DriftHit | None:
    date_str, title, url = parse_drift_note(prior_state.get("drift_note") or "")
    if not url or not date_str:
        return None
    venue = "flips" if title.startswith("Formal Conjectures flipped ") else "prior"
    return DriftHit(
        venue=venue,
        title=title or url,
        url=url,
        date=date_str,
        checked_at=prior_state.get("drift_checked_at") or "",
    )


@dataclasses.dataclass(frozen=True)
class _EntryDriftContext:
    entry: CuratedProblem
    prior_state: dict[str, str]
    primary_hits: list[DriftHit]
    valid_prior_hit: DriftHit | None
    prior_was_evicted: bool
    any_venue_failed: bool
    phrases: tuple[str, ...]
    checked_at: str = ""
    partial_refresh: bool = False


def select_drift_entries(
    entries: Sequence[CuratedProblem],
    previous_problems: Sequence[Mapping[str, str]] = (),
    limit: int | None = None,
) -> set[str]:
    """Select non-settled entries for per-phrase literature queries, prioritizing unchecked then oldest checked."""
    candidates = [
        (idx, entry)
        for idx, entry in enumerate(entries)
        if entry.status != "settled" and parse_semicolon_tokens(entry.watch_query)
    ]
    if limit is None or limit <= 0 or limit >= len(candidates):
        return {entry.id for _, entry in candidates}

    prior_by_id = {_clean_text(row.get("id")): row for row in previous_problems if _clean_text(row.get("id"))}

    def _priority_key(item: tuple[int, CuratedProblem]) -> tuple[int, str, int]:
        idx, entry = item
        prior = _extract_valid_prior(prior_by_id.get(entry.id), entry)
        checked_at = prior["drift_checked_at"]
        is_checked = 1 if (prior["drift"] != "unchecked" and checked_at) else 0
        return (is_checked, checked_at, idx)

    ranked = sorted(candidates, key=_priority_key)
    return {entry.id for _, entry in ranked[:limit]}


def _record_venue_health(
    health: dict[str, dict[str, str]] | None,
    venue: str,
    status: str,
    backend: str,
    error: str = "",
) -> None:
    if health is None:
        return
    prev = health.get(venue)
    if prev is None or _VENUE_SEVERITY.get(status, 0) >= _VENUE_SEVERITY.get(prev.get("status", "ok"), 0):
        health[venue] = {"status": status, "backend": backend, "error": error}


def check_curated_drift(
    entries: Sequence[CuratedProblem],
    *,
    run_live: bool = False,
    previous_problems: Sequence[Mapping[str, str]] = (),
    mentions_rows: Sequence[Mapping[str, str]] = (),
    flips_rows: Sequence[Mapping[str, str]] = (),
    snapshot_date: str = "",
    openalex_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    arxiv_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    zenodo_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    datacite_feed_fetcher: Callable[[Sequence[tuple[str, str]], str, str], VenueFetchResult] | None = None,
    datacite_covered_until: str = "",
    datacite_feed_out: dict[str, str] | None = None,
    hexagon_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    hexagon_feed_fetcher: Callable[[Sequence[tuple[str, str]]], VenueFetchResult] | None = None,
    palomar_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    palomar_feed_fetcher: Callable[[Sequence[tuple[str, str]]], VenueFetchResult] | None = None,
    fc_prs_fetcher: Callable[[], Sequence[Mapping[str, object]] | VenueFetchResult] | None = None,
    github_repo_feed_fetcher: Callable[[Sequence[tuple[str, str]]], VenueFetchResult] | None = None,
    live_miners_feed_fetcher: Callable[[Sequence[tuple[str, str]]], VenueFetchResult] | None = None,
    venue_health_out: dict[str, dict[str, str]] | None = None,
    drift_limit: int | None = None,
    progress: Callable[[str], None] | None = None,
    sleep: Callable[[float], None] | None = None,
    arxiv_pause: float = ARXIV_REQUEST_PAUSE,
    max_consecutive_failures: int = VENUE_CONSECUTIVE_FAILURE_LIMIT,
    now: datetime.datetime | None = None,
) -> dict[str, dict[str, str]]:
    """Evaluate drift state for every curated problem, skipping external calls for settled rows."""
    now_dt = now or datetime.datetime.now(datetime.timezone.utc)
    if now_dt.tzinfo is None:
        now_dt = now_dt.replace(tzinfo=datetime.timezone.utc)
    now_iso = now_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    fallback_date = now_dt.date().isoformat()

    def _emit(message: str) -> None:
        if progress is not None:
            progress(message)

    prior_by_id = {_clean_text(row.get("id")): row for row in previous_problems if _clean_text(row.get("id"))}
    entries_by_id = {entry.id: entry for entry in entries}
    any_custom = any(
        f is not None
        for f in (
            openalex_fetcher, arxiv_fetcher, zenodo_fetcher, hexagon_fetcher, hexagon_feed_fetcher,
            palomar_fetcher, palomar_feed_fetcher, fc_prs_fetcher, github_repo_feed_fetcher,
            live_miners_feed_fetcher,
        )
    )
    use_parallel = (not any_custom) and (datacite_feed_fetcher is None)
    if any_custom:
        active_venues: list[tuple[str, Callable[[str, str], Sequence[DriftHit] | VenueFetchResult]]] = []
        if openalex_fetcher is not None:
            active_venues.append(("openalex", openalex_fetcher))
        if arxiv_fetcher is not None:
            active_venues.append(("arxiv", arxiv_fetcher))
        if zenodo_fetcher is not None:
            active_venues.append(("zenodo", zenodo_fetcher))
        if hexagon_fetcher is not None:
            active_venues.append(("hexagon", hexagon_fetcher))
        if palomar_fetcher is not None:
            active_venues.append(("palomar", palomar_fetcher))
    else:
        active_venues = [
            ("openalex", _venues_fetch_openalex_or_crossref_drift),
            ("arxiv", _venues_fetch_arxiv_drift),
        ]

    def _load_fc_prs() -> tuple[list[Mapping[str, object]], bool, tuple[str, str, str]]:
        t_start = time.monotonic()
        pr_loader = fc_prs_fetcher if fc_prs_fetcher is not None else _venues_fetch_fc_open_prs
        try:
            raw_prs = pr_loader()
        except Exception as exc:
            _emit(f"drift: fc_prs failed in {time.monotonic() - t_start:.1f}s ({exc})")
            return [], True, ("error", "github_graphql", str(exc))
        if isinstance(raw_prs, VenueFetchResult):
            health_ev = (raw_prs.status, raw_prs.backend, raw_prs.error)
            if raw_prs.status in ("ok", "fallback_ok"):
                items = [item for item in raw_prs.items if isinstance(item, Mapping)]
                _emit(f"drift: fc_prs done in {time.monotonic() - t_start:.1f}s ({len(items)} open PRs)")
                return items, False, health_ev
            _emit(f"drift: fc_prs {raw_prs.status} in {time.monotonic() - t_start:.1f}s ({raw_prs.error})")
            return [], True, health_ev
        items = [item for item in raw_prs if isinstance(item, Mapping)]
        _emit(f"drift: fc_prs done in {time.monotonic() - t_start:.1f}s ({len(items)} open PRs)")
        return items, False, ("ok", "github_graphql", "")

    wait = sleep if sleep is not None else ((lambda _s: None) if any_custom else time.sleep)
    effective_arxiv_pause = arxiv_pause if (sleep is not None or arxiv_fetcher is not None) else 0.0

    settled_results: dict[str, dict[str, str]] = {}
    pending_by_id: dict[str, _EntryDriftContext] = {}
    hits_by_id: dict[str, list[DriftHit]] = {}
    live_meta: list[
        tuple[CuratedProblem, dict[str, str], tuple[str, ...], list[DriftHit], DriftHit | None, bool]
    ] = []

    for entry in entries:
        prior_state = _extract_valid_prior(prior_by_id.get(entry.id), entry)

        if entry.status == "settled":
            settled_checked_at = (
                now_iso
                if run_live
                else (
                    prior_state["drift_checked_at"]
                    if prior_state["drift"] == "current" and prior_state["drift_checked_at"]
                    else f"{entry.evidence_date}T00:00:00Z"
                )
            )
            settled_results[entry.id] = {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": settled_checked_at,
                "drift_note": "",
            }
            continue

        local_raw = _collect_local_hits(entry, mentions_rows, flips_rows, snapshot_date, fallback_date)
        prior_hit = _prior_as_hit(prior_state)
        prior_filtered = _filter_and_dedupe_hits([prior_hit], entry) if prior_hit is not None else []
        valid_prior_hit = prior_filtered[0] if prior_filtered else None
        prior_note = prior_state["drift_note"]
        prior_was_evicted = bool(prior_note) and (valid_prior_hit is None) and (
            prior_hit is not None
            or is_omnibus_noise_hit(DriftHit(venue="prior", title=prior_note, url="", date=""))
            or is_mismatched_erdos_number_hit(
                DriftHit(venue="prior", title=prior_note, url="", date=""), entry
            )
        )

        if not run_live:
            local_hits = _filter_and_dedupe_hits(local_raw, entry)
            batch_hits = list(local_hits)
            if valid_prior_hit is not None:
                prior_key = _hit_dedupe_key(valid_prior_hit)
                if all(_hit_dedupe_key(h) != prior_key for h in batch_hits):
                    batch_hits.append(valid_prior_hit)
            hits_by_id[entry.id] = batch_hits
            pending_by_id[entry.id] = _EntryDriftContext(
                entry=entry,
                prior_state=prior_state,
                primary_hits=local_hits,
                valid_prior_hit=valid_prior_hit,
                prior_was_evicted=prior_was_evicted,
                any_venue_failed=False,
                phrases=(),
            )
            continue

        phrases = parse_semicolon_tokens(entry.watch_query)
        live_meta.append((entry, prior_state, phrases, list(local_raw), valid_prior_hit, prior_was_evicted))

    want_fc_prs = run_live and (fc_prs_fetcher is not None or not any_custom)
    fc_open_prs: list[Mapping[str, object]] = []
    fc_prs_failed = False

    if want_fc_prs and not live_meta:
        fc_open_prs, fc_prs_failed, fc_health = _load_fc_prs()
        _record_venue_health(venue_health_out, "drift_fc_prs", *fc_health)

    if run_live and live_meta:
        selected_per_phrase_ids = select_drift_entries(entries, previous_problems, limit=drift_limit)
        all_live_tasks = [
            (entry.id, phrase, entry.evidence_date)
            for entry, _prior, phrases, _cand, _vprior, _ev in live_meta
            for phrase in phrases
        ]
        per_phrase_tasks = [
            task for task in all_live_tasks if task[0] in selected_per_phrase_ids
        ]
        feed_queries = [(entry_id, phrase) for entry_id, phrase, _ in all_live_tasks]

        _emit(
            f"drift: starting ({len(live_meta)} active entries, "
            f"{len(selected_per_phrase_ids)} selected for per-phrase literature, "
            f"{len(per_phrase_tasks)} per-phrase queries, {len(feed_queries)} feed queries)"
        )

        want_datacite_feed = (not any_custom) or (datacite_feed_fetcher is not None)

        def _load_datacite_feed() -> tuple[VenueFetchResult, str, str]:
            t_start = time.monotonic()
            feed_fn = datacite_feed_fetcher or _venues_fetch_datacite_registered_window
            cursor = datacite_covered_until or DATACITE_FEED_BOOTSTRAP_CURSOR
            start_date = ""
            try:
                covered_dt = datetime.datetime.fromisoformat(cursor.replace("Z", "+00:00"))
                start_dt = min(covered_dt - DATACITE_FEED_OVERLAP, now_dt)
                start = start_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
                start_date = start[:10]
                res = feed_fn(feed_queries, start, now_iso)
            except Exception as exc:
                res = VenueFetchResult("error", "datacite", [], f"DataCite feed error: {exc}", complete=False)
            _emit(
                f"drift: zenodo_datacite done in {time.monotonic() - t_start:.1f}s "
                f"(status={res.status}, complete={res.complete}, hits={len(res.items)})"
            )
            return res, start_date, cursor

        def _run_venue_batch(
            venue_name: str,
            fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult],
            tasks: Sequence[tuple[str, str, str]],
        ) -> tuple[dict[str, list[DriftHit]], set[str], list[tuple[str, str, str]], dict[str, list[str]]]:
            t_batch = time.monotonic()
            venue_hits: dict[str, list[DriftHit]] = {}
            failed_entries: set[str] = set()
            health_events: list[tuple[str, str, str]] = []
            checked_by_entry: dict[str, list[str]] = {}

            if venue_name == "arxiv" and use_parallel and sleep is None and len(tasks) > 1:
                lock = threading.Lock()
                next_idx = 0
                consecutive_failures = 0
                tripped = False

                def _arxiv_worker() -> None:
                    nonlocal next_idx, consecutive_failures, tripped
                    while True:
                        with lock:
                            if tripped or next_idx >= len(tasks):
                                return
                            if max_consecutive_failures > 0 and consecutive_failures >= max_consecutive_failures:
                                tripped = True
                                for rem_entry_id, _rem_phrase, _rem_date in tasks[next_idx:]:
                                    failed_entries.add(rem_entry_id)
                                next_idx = len(tasks)
                                return
                            idx = next_idx
                            next_idx += 1
                        entry_id, phrase, evidence_date = tasks[idx]
                        try:
                            raw_res = fetcher(phrase, evidence_date)
                        except Exception as exc:
                            with lock:
                                consecutive_failures += 1
                                failed_entries.add(entry_id)
                                health_events.append(("error", venue_name, str(exc)))
                            continue
                        with lock:
                            if isinstance(raw_res, VenueFetchResult):
                                health_events.append((raw_res.status, raw_res.backend, raw_res.error))
                                if raw_res.fetched_at:
                                    checked_by_entry.setdefault(entry_id, []).append(raw_res.fetched_at)
                                if raw_res.status in ("ok", "fallback_ok"):
                                    consecutive_failures = 0
                                    venue_hits.setdefault(entry_id, []).extend(_items_to_drift_hits(raw_res.items))
                                else:
                                    consecutive_failures += 1
                                    failed_entries.add(entry_id)
                            else:
                                consecutive_failures = 0
                                health_events.append(("ok", venue_name, ""))
                                venue_hits.setdefault(entry_id, []).extend(_items_to_drift_hits(raw_res))

                worker_count = min(6, len(tasks))
                with concurrent.futures.ThreadPoolExecutor(max_workers=worker_count) as arxiv_pool:
                    workers = [arxiv_pool.submit(_arxiv_worker) for _ in range(worker_count)]
                    for worker in workers:
                        worker.result()

                _emit(
                    f"drift: {venue_name} done in {time.monotonic() - t_batch:.1f}s "
                    f"({len(tasks)} queries, {sum(len(v) for v in venue_hits.values())} hits, "
                    f"{len(failed_entries)} failed entries)"
                )
                return venue_hits, failed_entries, health_events, checked_by_entry

            consecutive_failures = 0
            venue_calls = 0
            prev_took_network = False

            for idx, (entry_id, phrase, evidence_date) in enumerate(tasks):
                if max_consecutive_failures > 0 and consecutive_failures >= max_consecutive_failures:
                    for rem_entry_id, _rem_phrase, _rem_date in tasks[idx:]:
                        failed_entries.add(rem_entry_id)
                    break
                if venue_name == "arxiv" and venue_calls > 0 and effective_arxiv_pause > 0:
                    if sleep is not None or prev_took_network:
                        wait(effective_arxiv_pause)
                venue_calls += 1
                t0 = time.monotonic()
                try:
                    raw_res = fetcher(phrase, evidence_date)
                except Exception as exc:
                    prev_took_network = (time.monotonic() - t0) > 0.05
                    consecutive_failures += 1
                    failed_entries.add(entry_id)
                    health_events.append(("error", venue_name, str(exc)))
                    continue
                prev_took_network = (time.monotonic() - t0) > 0.05

                if isinstance(raw_res, VenueFetchResult):
                    health_events.append((raw_res.status, raw_res.backend, raw_res.error))
                    if raw_res.fetched_at:
                        checked_by_entry.setdefault(entry_id, []).append(raw_res.fetched_at)
                    if raw_res.status in ("ok", "fallback_ok"):
                        consecutive_failures = 0
                        venue_hits.setdefault(entry_id, []).extend(_items_to_drift_hits(raw_res.items))
                    else:
                        consecutive_failures += 1
                        failed_entries.add(entry_id)
                else:
                    consecutive_failures = 0
                    health_events.append(("ok", venue_name, ""))
                    venue_hits.setdefault(entry_id, []).extend(_items_to_drift_hits(raw_res))

                if progress is not None and venue_calls % 25 == 0 and venue_calls < len(tasks):
                    _emit(
                        f"drift: {venue_name} {venue_calls}/{len(tasks)} queries "
                        f"({time.monotonic() - t_batch:.1f}s)"
                    )

            _emit(
                f"drift: {venue_name} done in {time.monotonic() - t_batch:.1f}s "
                f"({venue_calls}/{len(tasks)} queries, {sum(len(v) for v in venue_hits.values())} hits, "
                f"{len(failed_entries)} failed entries)"
            )
            return venue_hits, failed_entries, health_events, checked_by_entry

        def _fetch_feed_venue(
            venue_key: str,
            default_backend: str,
            error_prefix: str,
            feed_fn: Callable[[Sequence[tuple[str, str]]], VenueFetchResult],
        ) -> tuple[str, VenueFetchResult]:
            t_start = time.monotonic()
            try:
                res = feed_fn(feed_queries)
            except Exception as exc:
                res = VenueFetchResult("error", default_backend, [], f"{error_prefix}: {exc}", complete=False)
            _emit(
                f"drift: {venue_key} done in {time.monotonic() - t_start:.1f}s "
                f"(status={res.status}, complete={res.complete}, hits={len(res.items)})"
            )
            return venue_key, res

        feed_specs: list[tuple[str, str, str, Callable[[Sequence[tuple[str, str]]], VenueFetchResult]]] = []
        if feed_queries:
            if hexagon_fetcher is None and (not any_custom or hexagon_feed_fetcher is not None):
                feed_specs.append((
                    "drift_hexagon",
                    "hexagon",
                    "HexagonMath feed error",
                    hexagon_feed_fetcher or _venues_fetch_hexagon_drift_feed,
                ))
            if palomar_fetcher is None and (not any_custom or palomar_feed_fetcher is not None):
                feed_specs.append((
                    "drift_palomar",
                    "palomar",
                    "Palomar feed error",
                    palomar_feed_fetcher or _venues_fetch_palomar_drift_feed,
                ))
            if not any_custom or github_repo_feed_fetcher is not None:
                feed_specs.append((
                    "drift_github_repos",
                    "github_search",
                    "GitHub repo drift feed error",
                    github_repo_feed_fetcher or _venues_fetch_github_repo_drift_feed,
                ))
            if not any_custom or live_miners_feed_fetcher is not None:
                feed_specs.append((
                    "drift_live_miners",
                    "live_miners",
                    "Live miners drift feed error",
                    live_miners_feed_fetcher or _venues_fetch_live_miners_drift_feed,
                ))

        feed_result: VenueFetchResult | None = None
        feed_start_date = ""
        feed_cursor = ""
        fc_health_event: tuple[str, str, str] | None = None
        batch_outputs: list[
            tuple[str, dict[str, list[DriftHit]], set[str], list[tuple[str, str, str]], dict[str, list[str]]]
        ] = []
        feed_outputs: list[tuple[str, VenueFetchResult]] = []

        if use_parallel:
            stage_count = (
                int(want_fc_prs)
                + int(want_datacite_feed)
                + len(active_venues)
                + len(feed_specs)
            )
            with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(8, stage_count))) as pool:
                fc_fut = pool.submit(_load_fc_prs) if want_fc_prs else None
                dc_fut = pool.submit(_load_datacite_feed) if want_datacite_feed else None
                batch_futs = [
                    (vname, pool.submit(_run_venue_batch, vname, vfn, per_phrase_tasks))
                    for vname, vfn in active_venues
                ]
                feed_futs = [
                    pool.submit(_fetch_feed_venue, vkey, backend, err_prefix, fn)
                    for vkey, backend, err_prefix, fn in feed_specs
                ]
                if fc_fut is not None:
                    fc_open_prs, fc_prs_failed, fc_health_event = fc_fut.result()
                if dc_fut is not None:
                    feed_result, feed_start_date, feed_cursor = dc_fut.result()
                for vname, fut in batch_futs:
                    vhits, vfail, vhealth, vchecked = fut.result()
                    batch_outputs.append((vname, vhits, vfail, vhealth, vchecked))
                for fut in feed_futs:
                    feed_outputs.append(fut.result())
        else:
            if want_fc_prs:
                fc_open_prs, fc_prs_failed, fc_health_event = _load_fc_prs()
            if want_datacite_feed:
                feed_result, feed_start_date, feed_cursor = _load_datacite_feed()
            for vname, vfn in active_venues:
                vhits, vfail, vhealth, vchecked = _run_venue_batch(vname, vfn, per_phrase_tasks)
                batch_outputs.append((vname, vhits, vfail, vhealth, vchecked))
            for vkey, backend, err_prefix, fn in feed_specs:
                feed_outputs.append(_fetch_feed_venue(vkey, backend, err_prefix, fn))

        if fc_health_event is not None:
            _record_venue_health(venue_health_out, "drift_fc_prs", *fc_health_event)

        if feed_result is not None and datacite_feed_out is not None:
            datacite_feed_out["status"] = (
                "partial" if feed_result.status == "ok" and not feed_result.complete else feed_result.status
            )
            datacite_feed_out["covered_until"] = max(feed_cursor, feed_result.covered_until)
            datacite_feed_out["checked_at"] = feed_result.fetched_at
            datacite_feed_out["error"] = feed_result.error
            seen_dois = {
                str(d).lower()
                for d in (datacite_feed_out.get("matched_dois") or ())
                if str(d).strip()
            }
            for item in feed_result.items:
                for doi in re.findall(r"10\.5281/zenodo\.\d+", str((item or {}).get("url", "")), re.I):
                    seen_dois.add(doi.lower())
            datacite_feed_out["matched_dois"] = sorted(seen_dois)

        merged_hits: dict[str, list[DriftHit]] = {}
        failed_by_entry: set[str] = set()
        checked_by_entry: dict[str, list[str]] = {}
        for vname, vhits, vfail, vhealth, vchecked in batch_outputs:
            for eid, items in vhits.items():
                merged_hits.setdefault(eid, []).extend(items)
            failed_by_entry.update(vfail)
            for eid, stamps in vchecked.items():
                checked_by_entry.setdefault(eid, []).extend(stamps)
            for status, backend, err in vhealth:
                _record_venue_health(venue_health_out, f"drift_{vname}", status, backend, err)

        feed_entry_ids = list(dict.fromkeys(entry_id for entry_id, _ in feed_queries))
        for venue_key, res in feed_outputs:
            status = "error" if res.status in ("ok", "fallback_ok") and not res.complete else res.status
            _record_venue_health(venue_health_out, venue_key, status, res.backend, res.error)
            for item in res.items:
                if not isinstance(item, Mapping):
                    continue
                entry_id = _clean_text(item.get("problem_id"))
                if entry_id:
                    merged_hits.setdefault(entry_id, []).extend(_items_to_drift_hits((item,)))
            for entry_id in feed_entry_ids:
                if res.fetched_at:
                    checked_by_entry.setdefault(entry_id, []).append(res.fetched_at)
                if not res.complete or res.status not in ("ok", "fallback_ok"):
                    failed_by_entry.add(entry_id)

        feed_by_id: dict[str, list[DriftHit]] = {}
        concepts_by_doi: dict[str, str] = {}
        if feed_result is not None:
            feed_status = "error" if feed_result.status == "ok" and not feed_result.complete else feed_result.status
            _record_venue_health(venue_health_out, "drift_zenodo", feed_status, feed_result.backend, feed_result.error)
            if feed_result.fetched_at:
                for entry, *_ in live_meta:
                    checked_by_entry.setdefault(entry.id, []).append(feed_result.fetched_at)
            for item in feed_result.items:
                eid = _clean_text(item.get("problem_id"))
                if not eid:
                    continue
                url = _clean_text(item.get("url"))
                concept = _clean_text(item.get("concept_doi"))
                if concept:
                    concepts_by_doi[concept] = concept
                    doi = _extract_doi(url)
                    if doi:
                        concepts_by_doi[doi] = concept
                feed_by_id.setdefault(eid, []).append(
                    DriftHit(
                        venue="zenodo_datacite",
                        title=_clean_text(item.get("title")),
                        url=url,
                        date=_clean_text(item.get("date")),
                        extra_urls=tuple(item.get("extra_urls") or ()),
                        checked_at=feed_result.fetched_at,
                        concept_doi=concept,
                    )
                )
            if feed_result.status not in ("ok", "fallback_ok") or not feed_result.complete:
                failed_by_entry.update(entry.id for entry, *_ in live_meta)

        for entry, prior_state, phrases, candidate_hits, valid_prior_hit, prior_was_evicted in live_meta:
            if fc_open_prs:
                candidate_hits.extend(match_formal_conjectures_prs(entry, fc_open_prs))
            candidate_hits.extend(merged_hits.get(entry.id, ()))
            candidate_hits.extend(feed_by_id.get(entry.id, ()))
            if concepts_by_doi:
                candidate_hits = [_with_datacite_concept(hit, concepts_by_doi) for hit in candidate_hits]
                if valid_prior_hit is not None:
                    valid_prior_hit = _with_datacite_concept(valid_prior_hit, concepts_by_doi)
                    if _is_self_hit(valid_prior_hit, entry.source_url):
                        valid_prior_hit = None
                        prior_was_evicted = True
            # The rolling feed cannot rediscover deposits from before its window.
            if (
                valid_prior_hit is not None
                and valid_prior_hit.date <= feed_start_date
                and _extract_doi(valid_prior_hit.url).startswith("10.5281/zenodo.")
            ):
                prior_key = _hit_dedupe_key(valid_prior_hit)
                if all(_hit_dedupe_key(hit) != prior_key for hit in candidate_hits):
                    candidate_hits.append(valid_prior_hit)
            any_venue_failed = fc_prs_failed or (entry.id in failed_by_entry)
            partial_refresh = bool(active_venues) and bool(phrases) and (entry.id not in selected_per_phrase_ids)
            unique_hits = _filter_and_dedupe_hits(candidate_hits, entry)
            batch_hits = list(unique_hits)
            if (any_venue_failed or partial_refresh) and valid_prior_hit is not None:
                prior_key = _hit_dedupe_key(valid_prior_hit)
                if all(_hit_dedupe_key(h) != prior_key for h in batch_hits):
                    batch_hits.append(valid_prior_hit)
            hits_by_id[entry.id] = batch_hits
            pending_by_id[entry.id] = _EntryDriftContext(
                entry=entry,
                prior_state=prior_state,
                primary_hits=unique_hits,
                valid_prior_hit=valid_prior_hit,
                prior_was_evicted=prior_was_evicted,
                any_venue_failed=any_venue_failed,
                phrases=phrases,
                # Store the true minimum over the responses that covered this row.
                checked_at=min(checked_by_entry.get(entry.id, ()), default=""),
                partial_refresh=partial_refresh,
            )

    filtered_hits_by_id = _suppress_omnibus_fanout(hits_by_id, entries_by_id)

    results: dict[str, dict[str, str]] = {}
    for entry in entries:
        if entry.id in settled_results:
            results[entry.id] = settled_results[entry.id]
            continue

        ctx = pending_by_id[entry.id]
        prior_state = ctx.prior_state
        surviving = filtered_hits_by_id.get(entry.id, ())
        surviving_keys = {_hit_dedupe_key(h) for h in surviving}

        valid_prior_hit = ctx.valid_prior_hit
        prior_key = _hit_dedupe_key(valid_prior_hit) if valid_prior_hit is not None else ""
        prior_survived = (valid_prior_hit is not None) and (
            valid_prior_hit.venue == "flips" or prior_key in surviving_keys
        )
        evicted = ctx.prior_was_evicted or (valid_prior_hit is not None and not prior_survived)
        surviving_primary = [
            h for h in ctx.primary_hits if h.venue == "flips" or _hit_dedupe_key(h) in surviving_keys
        ]

        if not run_live or ctx.partial_refresh:
            if surviving_primary:
                combined = list(surviving_primary)
                if prior_survived and valid_prior_hit is not None:
                    if all(_hit_dedupe_key(h) != prior_key for h in combined):
                        combined.append(valid_prior_hit)
                combined.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
                newest = combined[0]
                hit_count = (
                    max(len(combined), int(prior_state["drift_hits"]))
                    if (prior_survived and not evicted)
                    else len(combined)
                )
                prior_date, _, prior_url = parse_drift_note(prior_state["drift_note"])
                deterministic_checked_at = (
                    prior_state["drift_checked_at"]
                    if (
                        prior_state["drift"] == "moved"
                        and not evicted
                        and prior_url == newest.url
                        and prior_date == newest.date
                        and prior_state["drift_checked_at"]
                    )
                    else (newest.checked_at or (f"{newest.date}T00:00:00Z" if newest.date else now_iso))
                )
                results[entry.id] = {
                    "drift": "moved",
                    "drift_hits": str(hit_count),
                    "drift_checked_at": deterministic_checked_at,
                    "drift_note": format_drift_note(newest.date, newest.title, newest.url),
                }
            elif evicted:
                results[entry.id] = _blank_drift_state()
            else:
                results[entry.id] = prior_state
            continue

        if surviving_primary:
            combined = list(surviving_primary)
            if ctx.any_venue_failed and prior_survived and valid_prior_hit is not None:
                if all(_hit_dedupe_key(h) != prior_key for h in combined):
                    combined.append(valid_prior_hit)
            combined.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
            newest = combined[0]
            hit_count = (
                max(len(combined), int(prior_state["drift_hits"]))
                if (ctx.any_venue_failed and prior_survived)
                else len(combined)
            )
            results[entry.id] = {
                "drift": "moved",
                "drift_hits": str(hit_count),
                "drift_checked_at": ctx.checked_at or min((h.checked_at for h in surviving_primary if h.checked_at), default=""),
                "drift_note": format_drift_note(newest.date, newest.title, newest.url),
            }
        elif ctx.any_venue_failed:
            if prior_survived:
                results[entry.id] = {
                    "drift": "moved",
                    "drift_hits": prior_state["drift_hits"],
                    "drift_checked_at": ctx.checked_at,
                    "drift_note": prior_state["drift_note"],
                }
            else:
                results[entry.id] = {
                    "drift": "unchecked",
                    "drift_hits": "0",
                    "drift_checked_at": ctx.checked_at,
                    "drift_note": "",
                }
        elif not ctx.phrases:
            results[entry.id] = {
                "drift": "unchecked",
                "drift_hits": "0",
                "drift_checked_at": ctx.checked_at,
                "drift_note": "",
            }
        else:
            results[entry.id] = {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": ctx.checked_at,
                "drift_note": "",
            }

    return results


def compute_catalog_local_drift(
    catalog_rows: Sequence[Mapping[str, str]],
    *,
    mentions_rows: Sequence[Mapping[str, str]] = (),
    flips_rows: Sequence[Mapping[str, str]] = (),
    mention_coverage: Mapping[str, Mapping[str, Mapping[str, str]]] | None = None,
    question_keys_by_id: Mapping[str, Sequence[str]] | None = None,
    snapshot_date: str = "",
) -> dict[str, dict[str, str]]:
    """Determine local drift states for catalog rows using already-fetched data without HTTP calls."""
    clean_snapshot_date = _valid_iso_date_prefix(snapshot_date)

    flips_by_lower: dict[str, Mapping[str, str]] = {}
    flips_by_stripped: dict[str, Mapping[str, str]] = {}
    for flip in flips_rows:
        decl = _clean_text(flip.get("declaration"))
        if not decl:
            continue
        flips_by_lower.setdefault(decl.lower(), flip)
        stripped = _strip_guillemets(decl).lower()
        if stripped:
            flips_by_stripped.setdefault(stripped, flip)

    mentions_by_key: dict[str, list[DriftHit]] = {}
    for row in mentions_rows:
        key_lower = _clean_text(row.get("key")).lower()
        link = str(row.get("link") or "").strip()
        if not key_lower or not link or is_self_repo_url(link):
            continue
        hit = DriftHit(
            venue=_clean_text(row.get("venue")) or "mentions",
            title=_clean_text(row.get("title")) or link,
            url=link,
            date=_valid_iso_date_prefix(row.get("date")),
            checked_at=_clean_text(row.get("checked_at")),
        )
        if is_omnibus_noise_hit(hit):
            continue
        mentions_by_key.setdefault(key_lower, []).append(hit)

    coverage_by_lower: dict[str, Mapping[str, Mapping[str, str]]] = {}
    if mention_coverage:
        for raw_key, venue_map in mention_coverage.items():
            norm_key = _clean_text(raw_key).lower()
            if norm_key and isinstance(venue_map, Mapping):
                coverage_by_lower[norm_key] = venue_map

    keys_by_id = question_keys_by_id or {}
    results: dict[str, dict[str, str]] = {}

    for row in catalog_rows:
        tier = _clean_text(row.get("tier"))
        if tier and tier != "catalog":
            continue
        row_id = _clean_text(row.get("id"))
        if not row_id:
            continue

        status = _clean_text(row.get("status"))
        if status == "settled":
            existing_checked = _clean_text(row.get("drift_checked_at"))
            ev_date = _valid_iso_date_prefix(row.get("evidence_date"))
            checked_at = existing_checked or (f"{ev_date}T00:00:00Z" if ev_date else "")
            results[row_id] = {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": checked_at,
                "drift_note": "",
            }
            continue

        flip = flips_by_lower.get(row_id.lower()) or flips_by_stripped.get(_strip_guillemets(row_id).lower())
        if flip is not None:
            decl = _clean_text(flip.get("declaration")) or row_id
            proof = _clean_text(flip.get("proof")) or "Formal Conjectures"
            link = str(flip.get("link") or "").strip() or UPSTREAM_FC_URL
            flip_date = _valid_iso_date_prefix(flip.get("date")) or clean_snapshot_date
            title = f"Formal Conjectures flipped {decl} to solved ({proof})"
            results[row_id] = {
                "drift": "moved",
                "drift_hits": "1",
                "drift_checked_at": f"{flip_date}T00:00:00Z" if flip_date else "",
                "drift_note": format_drift_note(flip_date, title, link),
            }
            continue

        origins = {tok.strip().lower() for tok in str(row.get("origin") or "").split(";") if tok.strip()}
        if "truth_mines" not in origins or status != "open":
            continue
        raw_keys = keys_by_id.get(row_id) or ()
        search_keys = tuple(dict.fromkeys(_clean_text(k) for k in raw_keys if _clean_text(k)))
        if not search_keys:
            continue

        source_url = str(row.get("source_url") or "").strip()
        by_dedupe: dict[str, DriftHit] = {}
        for key in search_keys:
            for hit in mentions_by_key.get(key.lower(), ()):
                if source_url and _is_self_hit(hit, source_url):
                    continue
                dkey = _hit_dedupe_key(hit)
                existing = by_dedupe.get(dkey)
                if existing is None or (hit.date, hit.checked_at, hit.title, hit.url) > (
                    existing.date,
                    existing.checked_at,
                    existing.title,
                    existing.url,
                ):
                    by_dedupe[dkey] = hit

        if by_dedupe:
            deduped = sorted(
                by_dedupe.values(),
                key=lambda h: (h.date, h.checked_at, h.title, h.url),
                reverse=True,
            )
            newest = deduped[0]
            checked_at = newest.checked_at or (f"{newest.date}T00:00:00Z" if newest.date else "")
            results[row_id] = {
                "drift": "moved",
                "drift_hits": str(len(deduped)),
                "drift_checked_at": checked_at,
                "drift_note": format_drift_note(newest.date, newest.title, newest.url),
            }
            continue

        if mention_coverage is not None:
            all_healthy = True
            checked_ats: list[str] = []
            for key in search_keys:
                venue_map = mention_coverage.get(key) or coverage_by_lower.get(key.lower())
                if not isinstance(venue_map, Mapping) or not venue_map:
                    all_healthy = False
                    break
                for info in venue_map.values():
                    if not isinstance(info, Mapping):
                        all_healthy = False
                        break
                    if _clean_text(info.get("status")).lower() not in _HEALTHY_COVERAGE_STATUSES:
                        all_healthy = False
                        break
                    ts = _clean_text(info.get("checked_at"))
                    if ts:
                        checked_ats.append(ts)
                if not all_healthy:
                    break
            if all_healthy:
                results[row_id] = {
                    "drift": "current",
                    "drift_hits": "0",
                    "drift_checked_at": max(checked_ats, default=""),
                    "drift_note": "",
                }

    return results


CURATED_DRIFT_RECALL_CASES: tuple[tuple[str, str, str], ...] = (
    ("polya-eigenvalue-conjecture", "Pólya's conjecture for Neumann eigenvalues of annuli", ""),
    (
        "polya-eigenvalue-conjecture",
        "New Qualitative and Quantitative Estimates for Neumann Eigenvalues toward Pólya's Conjecture",
        "",
    ),
    (
        "polya-eigenvalue-conjecture",
        "Strict Dirichlet Pólya inequality on simply connected planar domains",
        "",
    ),
    (
        "polya-eigenvalue-conjecture",
        "Strict Neumann Polya inequality on simply connected planar domains",
        "",
    ),
    ("fuglede-conjecture-1d", "Spectral unions of four intervals tile the real line", ""),
    (
        "fuglede-conjecture-1d",
        "Fuglede's conjecture holds on Z_{p^a q^b}",
        "We prove Fuglede's conjecture on cyclic groups of order p^a q^b.",
    ),
    ("fuglede-conjecture-1d", "Fuglede's Conjecture for Cyclic Groups of Square-free Order", ""),
    (
        "wilf-numerical-semigroup",
        "A Lean 4 proof of Wilf’s conjecture for embedding dimension four",
        "",
    ),
    (
        "cerny-conjecture",
        "The Černý (1969) conjecture holds for quasi-Eulerian automata of degree one",
        "Reset threshold bound for synchronizing automata.",
    ),
)


def evaluate_curated_drift_recall(
    entries_by_id: Mapping[str, CuratedProblem | str],
    cases: Sequence[tuple[str, str, str]] = CURATED_DRIFT_RECALL_CASES,
) -> dict[str, object]:
    """Check how many regression titles are caught by curated watch_query phrases."""
    applicable = 0
    caught = 0
    missed: list[str] = []
    for problem_id, title, abstract in cases:
        item = entries_by_id.get(problem_id)
        if item is None:
            continue
        applicable += 1
        watch_query = item.watch_query if isinstance(item, CuratedProblem) else str(item)
        phrases = parse_semicolon_tokens(watch_query)
        if any(_venues_query_matches_text(phrase, title, abstract) for phrase in phrases):
            caught += 1
        else:
            missed.append(f"{problem_id}: {title}")
    return {
        "caught": caught,
        "applicable": applicable,
        "total": len(cases),
        "missed": missed,
    }
