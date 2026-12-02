"""Curated frontier catalog, alias deduplication, and drift detection."""
from __future__ import annotations

import csv
import dataclasses
import datetime
import json
import os
import re
import time
import urllib.parse
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Callable, Mapping, Sequence

from venues import (
    ALL_MATH_ARXIV_CATEGORIES,
    VenueFetchResult,
    fetch_arxiv_drift as _venues_fetch_arxiv_drift,
    fetch_hexagon_drift as _venues_fetch_hexagon_drift,
    fetch_openalex_or_crossref_drift as _venues_fetch_openalex_or_crossref_drift,
    fetch_zenodo_drift as _venues_fetch_zenodo_drift,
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

ARXIV_REQUEST_PAUSE = 3.1
ARXIV_ATOM_NS = {"atom": "http://www.w3.org/2005/Atom"}
USER_AGENT = "truth-mines-frontier-map/2.0"
UPSTREAM_FC_URL = "https://github.com/google-deepmind/formal-conjectures"

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_ARXIV_URL_RE = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.|arxiv:)(\d{4}\.\d{4,5}|[a-z-]+(?:\.[a-z-]+)?/\d{7})(?:v\d+)?(?:\.pdf)?",
    re.I,
)
_DOI_RE = re.compile(r"(?:https?://(?:dx\.)?doi\.org/|doi:)?(10\.\d{4,9}/[^\s?#\]]+)", re.I)
_DRIFT_NOTE_RE = re.compile(r"^(\d{4}-\d{2}-\d{2}):\s*(.*?)\s*\[(https?://[^\]]+)\]$")
_VENUE_SEVERITY = {"ok": 0, "fallback_ok": 1, "rate_limited": 2, "error": 3}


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


def _clean_text(value: object) -> str:
    return re.sub(r"\s+", " ", str(value or "")).strip()


def _strip_guillemets(value: str) -> str:
    return value.replace("«", "").replace("»", "").strip()


def parse_semicolon_tokens(raw: str) -> tuple[str, ...]:
    tokens = [_clean_text(part) for part in str(raw or "").split(";")]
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
    """Parse and strictly validate curated frontier-map/curated.csv."""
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
    """Atomically write frontier-map/data/problems.csv."""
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
    if _clean_text(row.get("tier")) not in PROBLEM_TIERS:
        errors.append(f"Invalid tier {row.get('tier')!r} for problem {row_id!r}")
    if _clean_text(row.get("status")) not in STATUSES:
        errors.append(f"Invalid status {row.get('status')!r} for problem {row_id!r}")
    if _clean_text(row.get("verification")) not in VERIFICATIONS:
        errors.append(f"Invalid verification {row.get('verification')!r} for problem {row_id!r}")
    if _clean_text(row.get("attention")) not in ATTENTIONS:
        errors.append(f"Invalid attention {row.get('attention')!r} for problem {row_id!r}")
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


def _url_identities(urls: Sequence[str]) -> tuple[set[str], set[str], set[str]]:
    canon_urls: set[str] = set()
    arxiv_ids: set[str] = set()
    dois: set[str] = set()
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
    return canon_urls, arxiv_ids, dois


def _is_self_hit(hit: DriftHit, primary_source_url: str) -> bool:
    p_urls, p_arxiv, p_dois = _url_identities((primary_source_url,))
    h_urls, h_arxiv, h_dois = _url_identities((hit.url,) + hit.extra_urls)
    return bool((p_urls & h_urls) or (p_arxiv & h_arxiv) or (p_dois & h_dois))


def _hit_dedupe_key(hit: DriftHit) -> str:
    all_urls = (hit.url,) + hit.extra_urls
    for raw in all_urls:
        aid = _extract_arxiv_id(raw)
        if aid:
            return f"arxiv:{aid}"
    for raw in all_urls:
        doi = _extract_doi(raw)
        if doi:
            return f"doi:{doi}"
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


def _collect_local_hits(
    entry: CuratedProblem,
    mentions_rows: Sequence[Mapping[str, str]],
    flips_rows: Sequence[Mapping[str, str]],
    snapshot_date: str,
    fallback_date: str,
) -> list[DriftHit]:
    hits: list[DriftHit] = []
    phrases = [p.strip('"').lower() for p in parse_semicolon_tokens(entry.watch_query) if p.strip('"')]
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
        title_text = _clean_text(row.get("title")).lower()
        matched_phrase = any(phrase in key_text or phrase in title_text for phrase in phrases)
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


def _filter_and_dedupe_hits(hits: Sequence[DriftHit], entry: CuratedProblem) -> list[DriftHit]:
    by_key: dict[str, DriftHit] = {}
    for hit in hits:
        if not hit.url:
            continue
        if _is_self_hit(hit, entry.source_url):
            continue
        if not hit.bypass_date_gate:
            date_str = _valid_iso_date_prefix(hit.date)
            if not date_str or date_str <= entry.evidence_date:
                continue
            if date_str != hit.date:
                hit = dataclasses.replace(hit, date=date_str)
        dedupe_key = _hit_dedupe_key(hit)
        existing = by_key.get(dedupe_key)
        if existing is None or (hit.date, hit.title, hit.url) > (existing.date, existing.title, existing.url):
            by_key[dedupe_key] = hit
    return sorted(by_key.values(), key=lambda h: (h.date, h.title, h.url), reverse=True)


def _extract_valid_prior(prior: Mapping[str, str] | None, entry: CuratedProblem) -> dict[str, str]:
    blank = {
        "drift": "unchecked",
        "drift_hits": "0",
        "drift_checked_at": "",
        "drift_note": "",
    }
    if not prior:
        return blank
    status = _clean_text(prior.get("drift"))
    if status not in DRIFT_STATES:
        return blank
    prior_note = _clean_text(prior.get("drift_note"))
    prior_hit_date, _, _ = parse_drift_note(prior_note)
    prior_checked_at = _clean_text(prior.get("drift_checked_at"))
    prior_checked_date = _valid_iso_date_prefix(prior_checked_at)
    if prior_hit_date and entry.evidence_date >= prior_hit_date:
        return blank
    if prior_checked_date and entry.evidence_date > prior_checked_date:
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
    return DriftHit(
        venue="prior",
        title=title or url,
        url=url,
        date=date_str,
        checked_at=prior_state.get("drift_checked_at") or "",
    )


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
    hexagon_fetcher: Callable[[str, str], Sequence[DriftHit] | VenueFetchResult] | None = None,
    venue_health_out: dict[str, dict[str, str]] | None = None,
    sleep: Callable[[float], None] | None = None,
    arxiv_pause: float = ARXIV_REQUEST_PAUSE,
    now: datetime.datetime | None = None,
) -> dict[str, dict[str, str]]:
    """Evaluate drift state for every curated problem, skipping external calls for settled rows."""
    now_dt = now or datetime.datetime.now(datetime.timezone.utc)
    if now_dt.tzinfo is None:
        now_dt = now_dt.replace(tzinfo=datetime.timezone.utc)
    now_iso = now_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    fallback_date = now_dt.date().isoformat()

    prior_by_id = {_clean_text(row.get("id")): row for row in previous_problems if _clean_text(row.get("id"))}
    any_custom = any(f is not None for f in (openalex_fetcher, arxiv_fetcher, zenodo_fetcher, hexagon_fetcher))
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
    else:
        active_venues = [
            ("openalex", _venues_fetch_openalex_or_crossref_drift),
            ("arxiv", _venues_fetch_arxiv_drift),
            ("zenodo", _venues_fetch_zenodo_drift),
            ("hexagon", _venues_fetch_hexagon_drift),
        ]

    wait = sleep if sleep is not None else ((lambda _s: None) if any_custom else time.sleep)
    effective_arxiv_pause = arxiv_pause if (sleep is not None or arxiv_fetcher is not None) else 0.25
    arxiv_calls = 0

    results: dict[str, dict[str, str]] = {}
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
            results[entry.id] = {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": settled_checked_at,
                "drift_note": "",
            }
            continue

        local_raw = _collect_local_hits(entry, mentions_rows, flips_rows, snapshot_date, fallback_date)

        if not run_live:
            local_hits = _filter_and_dedupe_hits(local_raw, entry)
            if local_hits:
                prior_hit = _prior_as_hit(prior_state)
                combined = list(local_hits)
                if prior_hit is not None and not _is_self_hit(prior_hit, entry.source_url):
                    prior_key = _hit_dedupe_key(prior_hit)
                    if all(_hit_dedupe_key(h) != prior_key for h in combined):
                        combined.append(prior_hit)
                combined.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
                newest = combined[0]
                hit_count = max(len(combined), int(prior_state["drift_hits"]))
                prior_date, _, prior_url = parse_drift_note(prior_state["drift_note"])
                deterministic_checked_at = (
                    prior_state["drift_checked_at"]
                    if (
                        prior_state["drift"] == "moved"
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
            else:
                results[entry.id] = prior_state
            continue

        phrases = parse_semicolon_tokens(entry.watch_query)
        candidate_hits = list(local_raw)
        any_venue_failed = False

        for phrase in phrases:
            for venue_name, fetcher in active_venues:
                if venue_name == "arxiv":
                    if arxiv_calls > 0 and effective_arxiv_pause > 0:
                        wait(effective_arxiv_pause)
                    arxiv_calls += 1
                try:
                    raw_res = fetcher(phrase, entry.evidence_date)
                except Exception as exc:
                    any_venue_failed = True
                    _record_venue_health(venue_health_out, f"drift_{venue_name}", "error", venue_name, str(exc))
                    continue

                if isinstance(raw_res, VenueFetchResult):
                    _record_venue_health(
                        venue_health_out,
                        f"drift_{venue_name}",
                        raw_res.status,
                        raw_res.backend,
                        raw_res.error,
                    )
                    if raw_res.status in ("ok", "fallback_ok"):
                        candidate_hits.extend(_items_to_drift_hits(raw_res.items))
                    else:
                        any_venue_failed = True
                else:
                    _record_venue_health(venue_health_out, f"drift_{venue_name}", "ok", venue_name)
                    candidate_hits.extend(_items_to_drift_hits(raw_res))

        unique_hits = _filter_and_dedupe_hits(candidate_hits, entry)
        if unique_hits:
            if any_venue_failed:
                prior_hit = _prior_as_hit(prior_state)
                if prior_hit is not None and not _is_self_hit(prior_hit, entry.source_url):
                    prior_key = _hit_dedupe_key(prior_hit)
                    if all(_hit_dedupe_key(h) != prior_key for h in unique_hits):
                        unique_hits.append(prior_hit)
                        unique_hits.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
            newest = unique_hits[0]
            hit_count = max(len(unique_hits), int(prior_state["drift_hits"])) if any_venue_failed else len(unique_hits)
            results[entry.id] = {
                "drift": "moved",
                "drift_hits": str(hit_count),
                "drift_checked_at": now_iso,
                "drift_note": format_drift_note(newest.date, newest.title, newest.url),
            }
        elif any_venue_failed:
            results[entry.id] = {
                "drift": "unchecked",
                "drift_hits": prior_state["drift_hits"],
                "drift_checked_at": now_iso,
                "drift_note": prior_state["drift_note"],
            }
        elif not phrases:
            results[entry.id] = {
                "drift": "unchecked",
                "drift_hits": "0",
                "drift_checked_at": now_iso,
                "drift_note": "",
            }
        else:
            results[entry.id] = {
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": now_iso,
                "drift_note": "",
            }

    return results
