"""Curated flagship frontiers, local exclusions/claims registry, and drift detection."""
from __future__ import annotations

import csv
import dataclasses
import datetime
import json
import os
import re
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Callable, Mapping, Sequence

from venues import (
    VenueFetchResult,
    fetch_arxiv_drift as _venues_fetch_arxiv_drift,
    fetch_hexagon_drift as _venues_fetch_hexagon_drift,
    fetch_openalex_or_crossref_drift as _venues_fetch_openalex_or_crossref_drift,
    fetch_zenodo_drift as _venues_fetch_zenodo_drift,
)

FAMOUS_CURATED_FIELDS = (
    "id",
    "problem",
    "area",
    "overall_status",
    "smallest_open_case",
    "latest_result",
    "latest_date",
    "primary_source_url",
    "active_competitors",
    "gap_type",
    "verification_surface",
    "watch_query",
    "checked_at",
    "target_id",
)

EXCLUDED_CLAIMS_FIELDS = (
    "id",
    "problem",
    "category",
    "target_ids",
    "owner_or_source",
    "reason",
    "source_url",
    "recorded_at",
)

OVERALL_STATUSES = ("open", "partially_settled", "claimed_under_review", "settled")
GAP_TYPES = (
    "finite_window",
    "constant_tightening",
    "small_case",
    "counterexample_search",
    "existence",
    "structural",
)
VERIFICATION_SURFACES = ("lean", "sat_lrat", "exact_check", "sdp_lp_cert", "paper_proof")
LOCAL_CATEGORIES = ("claimed", "solved_trap", "crowded_swarm", "dead_end")
LOCAL_CATEGORY_PRIORITY = {
    "solved_trap": 4,
    "claimed": 3,
    "crowded_swarm": 2,
    "dead_end": 1,
}
DRIFT_STATUSES = ("not_checked", "current", "drift_detected", "incomplete")

FAMOUS_DRIFT_FIELDS = (
    "local_status",
    "drift_status",
    "drift_hits",
    "drift_latest_date",
    "drift_latest_title",
    "drift_latest_url",
    "drift_checked_at",
)
FAMOUS_DATA_FIELDS = FAMOUS_CURATED_FIELDS + FAMOUS_DRIFT_FIELDS

OPENALEX_WORKS_URL = "https://api.openalex.org/works"
ARXIV_API_URL = "https://export.arxiv.org/api/query"
ARXIV_REQUEST_PAUSE = 3.1
ARXIV_ATOM_NS = {"atom": "http://www.w3.org/2005/Atom"}
USER_AGENT = "truth-mines-frontier-map/1.0"
UPSTREAM_FC_URL = "https://github.com/google-deepmind/formal-conjectures"

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_ARXIV_URL_RE = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.|arxiv:)(\d{4}\.\d{4,5}|[a-z-]+(?:\.[a-z-]+)?/\d{7})(?:v\d+)?(?:\.pdf)?",
    re.I,
)
_DOI_RE = re.compile(r"(?:https?://(?:dx\.)?doi\.org/|doi:)?(10\.\d{4,9}/[^\s?#]+)", re.I)
_QUERY_TOKEN_RE = re.compile(r'"[^"]+"|\S+')
_ARXIV_SPECIAL_RE = re.compile(r"[():,'/+*-]")
_ARXIV_PREFIX_RE = re.compile(r"^(?:all|ti|au|abs|co|jr|cat|rn|id):", re.I)


@dataclasses.dataclass(frozen=True)
class FamousFrontier:
    id: str
    problem: str
    area: str
    overall_status: str
    smallest_open_case: str
    latest_result: str
    latest_date: str
    primary_source_url: str
    active_competitors: str
    gap_type: str
    verification_surface: str
    watch_query: str
    checked_at: str
    target_id: str

    def to_curated_dict(self) -> dict[str, str]:
        return {field: getattr(self, field) for field in FAMOUS_CURATED_FIELDS}


@dataclasses.dataclass(frozen=True)
class ExcludedClaim:
    id: str
    problem: str
    category: str
    target_ids: tuple[str, ...]
    owner_or_source: str
    reason: str
    source_url: str
    recorded_at: str

    def to_dict(self) -> dict[str, str]:
        return {
            "id": self.id,
            "problem": self.problem,
            "category": self.category,
            "target_ids": "; ".join(self.target_ids),
            "owner_or_source": self.owner_or_source,
            "reason": self.reason,
            "source_url": self.source_url,
            "recorded_at": self.recorded_at,
        }


@dataclasses.dataclass(frozen=True)
class LocalStatusIndex:
    exact: Mapping[str, str]
    lower: Mapping[str, str]
    stripped_exact: Mapping[str, str]
    stripped_lower: Mapping[str, str]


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


def load_famous_frontiers(path: Path) -> list[FamousFrontier]:
    """Parse and strictly validate curated frontier-map/famous-frontiers.csv."""
    raw_rows = _read_strict_csv(path, FAMOUS_CURATED_FIELDS)
    entries: list[FamousFrontier] = []
    seen_ids: set[str] = set()
    for idx, row in enumerate(raw_rows, start=2):
        row_id = _clean_text(row["id"])
        if not row_id:
            raise ValueError(f"Empty id at line {idx} in {Path(path).name}")
        norm_id = row_id.lower()
        if norm_id in seen_ids:
            raise ValueError(f"Duplicate id {row_id!r} in {Path(path).name}")
        seen_ids.add(norm_id)

        problem = _clean_text(row["problem"])
        area = _clean_text(row["area"])
        smallest_open_case = _clean_text(row["smallest_open_case"])
        latest_result = _clean_text(row["latest_result"])
        watch_query = _clean_text(row["watch_query"])
        for label, text in (
            ("problem", problem),
            ("area", area),
            ("smallest_open_case", smallest_open_case),
            ("latest_result", latest_result),
            ("watch_query", watch_query),
        ):
            if not text:
                raise ValueError(f"Missing required {label} in row {row_id!r}")

        entries.append(
            FamousFrontier(
                id=row_id,
                problem=problem,
                area=area,
                overall_status=_validate_enum(row["overall_status"], OVERALL_STATUSES, "overall_status", row_id),
                smallest_open_case=smallest_open_case,
                latest_result=latest_result,
                latest_date=_validate_iso_date(row["latest_date"], "latest_date", row_id),
                primary_source_url=_validate_https_url(
                    row["primary_source_url"], "primary_source_url", row_id, required=True
                ),
                active_competitors=_clean_text(row["active_competitors"]),
                gap_type=_validate_enum(row["gap_type"], GAP_TYPES, "gap_type", row_id),
                verification_surface=_validate_enum(
                    row["verification_surface"], VERIFICATION_SURFACES, "verification_surface", row_id
                ),
                watch_query=watch_query,
                checked_at=_validate_iso_date(row["checked_at"], "checked_at", row_id),
                target_id="; ".join(parse_semicolon_tokens(row["target_id"])),
            )
        )
    return entries


def load_excluded_and_claims(path: Path) -> list[ExcludedClaim]:
    """Parse, validate, and canonically sort curated frontier-map/excluded-and-claims.csv."""
    raw_rows = _read_strict_csv(path, EXCLUDED_CLAIMS_FIELDS)
    entries: list[ExcludedClaim] = []
    seen_ids: set[str] = set()
    for idx, row in enumerate(raw_rows, start=2):
        row_id = _clean_text(row["id"])
        if not row_id:
            raise ValueError(f"Empty id at line {idx} in {Path(path).name}")
        norm_id = row_id.lower()
        if norm_id in seen_ids:
            raise ValueError(f"Duplicate id {row_id!r} in {Path(path).name}")
        seen_ids.add(norm_id)

        problem = _clean_text(row["problem"])
        owner_or_source = _clean_text(row["owner_or_source"])
        reason = _clean_text(row["reason"])
        for label, text in (
            ("problem", problem),
            ("owner_or_source", owner_or_source),
            ("reason", reason),
        ):
            if not text:
                raise ValueError(f"Missing required {label} in row {row_id!r}")

        entries.append(
            ExcludedClaim(
                id=row_id,
                problem=problem,
                category=_validate_enum(row["category"], LOCAL_CATEGORIES, "category", row_id),
                target_ids=parse_semicolon_tokens(row["target_ids"]),
                owner_or_source=owner_or_source,
                reason=reason,
                source_url=_validate_https_url(row["source_url"], "source_url", row_id, required=False),
                recorded_at=_validate_iso_date(row["recorded_at"], "recorded_at", row_id),
            )
        )
    entries.sort(key=lambda entry: (-LOCAL_CATEGORY_PRIORITY[entry.category], entry.id))
    return entries


def _prefer_local_category(current: str, candidate: str) -> str:
    if not candidate:
        return current
    if not current:
        return candidate
    if LOCAL_CATEGORY_PRIORITY.get(candidate, 0) > LOCAL_CATEGORY_PRIORITY.get(current, 0):
        return candidate
    return current


def build_local_status_index(entries: Sequence[ExcludedClaim]) -> LocalStatusIndex:
    """Index every exclusion/claim id and semicolon-separated target_id by priority."""
    exact: dict[str, str] = {}
    lower: dict[str, str] = {}
    stripped_exact: dict[str, str] = {}
    stripped_lower: dict[str, str] = {}

    for entry in entries:
        keys = (entry.id,) + entry.target_ids
        for raw_key in keys:
            norm = _clean_text(raw_key)
            if not norm:
                continue
            exact[norm] = _prefer_local_category(exact.get(norm, ""), entry.category)
            norm_l = norm.lower()
            lower[norm_l] = _prefer_local_category(lower.get(norm_l, ""), entry.category)
            stripped = _strip_guillemets(norm)
            if stripped:
                stripped_exact[stripped] = _prefer_local_category(
                    stripped_exact.get(stripped, ""), entry.category
                )
                stripped_l = stripped.lower()
                stripped_lower[stripped_l] = _prefer_local_category(
                    stripped_lower.get(stripped_l, ""), entry.category
                )

    return LocalStatusIndex(
        exact=exact,
        lower=lower,
        stripped_exact=stripped_exact,
        stripped_lower=stripped_lower,
    )


def lookup_local_status(index: LocalStatusIndex | None, *keys: str) -> str:
    """Resolve the highest-priority local status across one or more candidate target keys."""
    if index is None:
        return ""
    best = ""
    for raw_key in keys:
        norm = _clean_text(raw_key)
        if not norm:
            continue
        matched = index.exact.get(norm)
        if not matched:
            matched = index.lower.get(norm.lower())
        if not matched:
            stripped = _strip_guillemets(norm)
            matched = index.stripped_exact.get(stripped) or index.stripped_lower.get(stripped.lower())
        if matched:
            best = _prefer_local_category(best, matched)
    return best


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


def overlay_local_status_on_csv(
    path: Path,
    key_column: str,
    index: LocalStatusIndex,
    expected_fields_without_local: Sequence[str],
) -> int:
    """Idempotently attach or refresh the trailing local_status column on a target CSV."""
    path = Path(path)
    if not path.is_file():
        return 0
    base_fields = list(expected_fields_without_local)
    if key_column not in base_fields:
        raise ValueError(f"Key column {key_column!r} not in expected fields {base_fields!r}")
    out_fields = base_fields + ["local_status"]

    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames not in (base_fields, out_fields):
            raise ValueError(
                f"Unexpected header in {path.name}: got {reader.fieldnames!r}, "
                f"expected {base_fields!r} or {out_fields!r}"
            )
        updated_rows: list[dict[str, str]] = []
        matched_count = 0
        for idx, row in enumerate(reader, start=2):
            if None in row or any(v is None for v in row.values()):
                raise ValueError(f"Malformed column count in {path.name} at line {idx}")
            out_row = {field: row.get(field, "") for field in base_fields}
            status = lookup_local_status(index, out_row[key_column])
            out_row["local_status"] = status
            if status:
                matched_count += 1
            updated_rows.append(out_row)

    _write_csv_atomic(path, out_fields, updated_rows)
    return matched_count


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


def _http_get(url: str, headers: Mapping[str, str], timeout: int = 20) -> str:
    request = urllib.request.Request(url, headers=dict(headers))
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read().decode("utf-8", errors="replace")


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


def _items_to_drift_hits(items: Sequence[Mapping[str, object]]) -> list[DriftHit]:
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
    """Query OpenAlex Works API (with Crossref fallback on 429/error) for works from latest_date onward."""
    res = _venues_fetch_openalex_or_crossref_drift(
        query,
        latest_date,
        api_key=api_key,
        http_get=http_get,
        timeout=timeout,
    )
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"OpenAlex/Crossref failed ({res.status})")
    return _items_to_drift_hits(res.items)


def _format_arxiv_search_query(phrase: str) -> str:
    tokens = _QUERY_TOKEN_RE.findall(_clean_text(phrase))
    parts: list[str] = []
    for tok in tokens:
        upper = tok.upper()
        if upper in ("AND", "OR", "ANDNOT"):
            if parts and parts[-1] not in ("AND", "OR", "ANDNOT"):
                parts.append(upper)
            continue
        if parts and parts[-1] not in ("AND", "OR", "ANDNOT"):
            parts.append("AND")
        if _ARXIV_PREFIX_RE.match(tok):
            parts.append(tok)
        elif tok.startswith('"') and tok.endswith('"'):
            parts.append(f"all:{tok}")
        elif _ARXIV_SPECIAL_RE.search(tok):
            parts.append(f'all:"{tok}"')
        else:
            parts.append(f"all:{tok}")
    while parts and parts[-1] in ("AND", "OR", "ANDNOT"):
        parts.pop()
    return " ".join(parts)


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


def fetch_arxiv_drift(
    query: str,
    latest_date: str,
    *,
    http_get: Callable[[str, Mapping[str, str], int], str] | None = None,
    timeout: int = 20,
) -> list[DriftHit]:
    """Query arXiv works via DataCite 10.48550 primary with Atom XML fallback."""
    res = _venues_fetch_arxiv_drift(
        query,
        latest_date,
        http_get=http_get,
        timeout=timeout,
    )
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
    """Query Zenodo REST API for concept-grouped works matching watch_query."""
    res = _venues_fetch_zenodo_drift(
        query,
        latest_date,
        http_get=http_get,
        timeout=timeout,
    )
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
    """Query HexagonMath JSON API for works matching watch_query."""
    res = _venues_fetch_hexagon_drift(
        query,
        latest_date,
        http_get=http_get,
        timeout=timeout,
    )
    if res.status not in ("ok", "fallback_ok"):
        raise RuntimeError(res.error or f"HexagonMath drift failed ({res.status})")
    return _items_to_drift_hits(res.items)


def _collect_local_hits(
    entry: FamousFrontier,
    mentions_rows: Sequence[Mapping[str, str]],
    flips_rows: Sequence[Mapping[str, str]],
    snapshot_date: str,
    fallback_date: str,
) -> list[DriftHit]:
    hits: list[DriftHit] = []
    phrases = [p.strip('"').lower() for p in parse_semicolon_tokens(entry.watch_query) if p.strip('"')]
    target_tokens = parse_semicolon_tokens(entry.target_id)
    target_lower = {t.lower() for t in target_tokens}
    target_stripped_lower = {_strip_guillemets(t).lower() for t in target_tokens}

    for row in mentions_rows:
        date_str = _valid_iso_date_prefix(row.get("date"))
        if not date_str or date_str <= entry.latest_date:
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

    if target_tokens:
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


def _filter_and_dedupe_hits(hits: Sequence[DriftHit], entry: FamousFrontier) -> list[DriftHit]:
    by_key: dict[str, DriftHit] = {}
    for hit in hits:
        if not hit.url:
            continue
        if _is_self_hit(hit, entry.primary_source_url):
            continue
        if not hit.bypass_date_gate:
            date_str = _valid_iso_date_prefix(hit.date)
            if not date_str or date_str <= entry.latest_date:
                continue
            if date_str != hit.date:
                hit = dataclasses.replace(hit, date=date_str)
        dedupe_key = _hit_dedupe_key(hit)
        existing = by_key.get(dedupe_key)
        if existing is None or (hit.date, hit.title, hit.url) > (existing.date, existing.title, existing.url):
            by_key[dedupe_key] = hit
    return sorted(by_key.values(), key=lambda h: (h.date, h.title, h.url), reverse=True)


def _extract_valid_prior(prior: Mapping[str, str] | None, entry: FamousFrontier) -> dict[str, str]:
    blank = {
        "drift_status": "not_checked",
        "drift_hits": "0",
        "drift_latest_date": "",
        "drift_latest_title": "",
        "drift_latest_url": "",
        "drift_checked_at": "",
    }
    if not prior:
        return blank
    status = _clean_text(prior.get("drift_status"))
    if status not in DRIFT_STATUSES:
        return blank
    prior_latest_date = _valid_iso_date_prefix(prior.get("drift_latest_date"))
    prior_checked_at = _clean_text(prior.get("drift_checked_at"))
    prior_checked_date = _valid_iso_date_prefix(prior_checked_at)
    if prior_latest_date and entry.latest_date >= prior_latest_date:
        return blank
    if prior_checked_date and entry.latest_date > prior_checked_date:
        return blank
    try:
        hits_int = max(0, int(prior.get("drift_hits") or 0))
    except ValueError:
        hits_int = 0
    return {
        "drift_status": status,
        "drift_hits": str(hits_int),
        "drift_latest_date": prior_latest_date,
        "drift_latest_title": _clean_text(prior.get("drift_latest_title")),
        "drift_latest_url": str(prior.get("drift_latest_url") or "").strip(),
        "drift_checked_at": prior_checked_at,
    }


def _prior_as_hit(prior_state: Mapping[str, str]) -> DriftHit | None:
    url = prior_state.get("drift_latest_url") or ""
    date_str = prior_state.get("drift_latest_date") or ""
    if not url or not date_str:
        return None
    return DriftHit(
        venue="prior",
        title=prior_state.get("drift_latest_title") or url,
        url=url,
        date=date_str,
        checked_at=prior_state.get("drift_checked_at") or "",
    )


_VENUE_SEVERITY = {"ok": 0, "fallback_ok": 1, "rate_limited": 2, "error": 3}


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


def check_frontiers_drift(
    entries: Sequence[FamousFrontier],
    *,
    run_live: bool = False,
    previous_rows: Sequence[Mapping[str, str]] = (),
    local_status_index: LocalStatusIndex | None = None,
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
) -> list[dict[str, str]]:
    """Evaluate drift state and local_status overlay for each curated famous frontier."""
    now_dt = now or datetime.datetime.now(datetime.timezone.utc)
    if now_dt.tzinfo is None:
        now_dt = now_dt.replace(tzinfo=datetime.timezone.utc)
    now_iso = now_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    fallback_date = now_dt.date().isoformat()

    prior_by_id = {_clean_text(row.get("id")): row for row in previous_rows if _clean_text(row.get("id"))}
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

    output_rows: list[dict[str, str]] = []
    for entry in entries:
        prior_state = _extract_valid_prior(prior_by_id.get(entry.id), entry)
        local_status = lookup_local_status(local_status_index, entry.id, *parse_semicolon_tokens(entry.target_id))

        if entry.overall_status == "settled":
            settled_checked_at = (
                now_iso
                if run_live
                else (
                    prior_state["drift_checked_at"]
                    if prior_state["drift_status"] == "current" and prior_state["drift_checked_at"]
                    else f"{entry.checked_at}T00:00:00Z"
                )
            )
            drift_state = {
                "drift_status": "current",
                "drift_hits": "0",
                "drift_latest_date": "",
                "drift_latest_title": "",
                "drift_latest_url": "",
                "drift_checked_at": settled_checked_at,
            }
            row_out = entry.to_curated_dict()
            row_out["local_status"] = local_status
            row_out.update(drift_state)
            output_rows.append(row_out)
            continue

        local_raw = _collect_local_hits(entry, mentions_rows, flips_rows, snapshot_date, fallback_date)

        if not run_live:
            local_hits = _filter_and_dedupe_hits(local_raw, entry)
            if local_hits:
                prior_hit = _prior_as_hit(prior_state)
                combined = list(local_hits)
                if prior_hit is not None and not _is_self_hit(prior_hit, entry.primary_source_url):
                    prior_key = _hit_dedupe_key(prior_hit)
                    if all(_hit_dedupe_key(h) != prior_key for h in combined):
                        combined.append(prior_hit)
                combined.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
                newest = combined[0]
                hit_count = max(len(combined), int(prior_state["drift_hits"]))
                deterministic_checked_at = (
                    prior_state["drift_checked_at"]
                    if (
                        prior_state["drift_status"] == "drift_detected"
                        and prior_state["drift_latest_url"] == newest.url
                        and prior_state["drift_checked_at"]
                    )
                    else (newest.checked_at or (f"{newest.date}T00:00:00Z" if newest.date else now_iso))
                )
                drift_state = {
                    "drift_status": "drift_detected",
                    "drift_hits": str(hit_count),
                    "drift_latest_date": newest.date,
                    "drift_latest_title": newest.title,
                    "drift_latest_url": newest.url,
                    "drift_checked_at": deterministic_checked_at,
                }
            else:
                drift_state = prior_state
        else:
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
                        raw_res = fetcher(phrase, entry.latest_date)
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
                    if prior_hit is not None and not _is_self_hit(prior_hit, entry.primary_source_url):
                        prior_key = _hit_dedupe_key(prior_hit)
                        if all(_hit_dedupe_key(h) != prior_key for h in unique_hits):
                            unique_hits.append(prior_hit)
                            unique_hits.sort(key=lambda h: (h.date, h.title, h.url), reverse=True)
                newest = unique_hits[0]
                hit_count = (
                    max(len(unique_hits), int(prior_state["drift_hits"]))
                    if any_venue_failed
                    else len(unique_hits)
                )
                drift_state = {
                    "drift_status": "drift_detected",
                    "drift_hits": str(hit_count),
                    "drift_latest_date": newest.date,
                    "drift_latest_title": newest.title,
                    "drift_latest_url": newest.url,
                    "drift_checked_at": now_iso,
                }
            elif any_venue_failed:
                drift_state = {
                    "drift_status": "incomplete",
                    "drift_hits": prior_state["drift_hits"],
                    "drift_latest_date": prior_state["drift_latest_date"],
                    "drift_latest_title": prior_state["drift_latest_title"],
                    "drift_latest_url": prior_state["drift_latest_url"],
                    "drift_checked_at": now_iso,
                }
            else:
                drift_state = {
                    "drift_status": "current",
                    "drift_hits": "0",
                    "drift_latest_date": "",
                    "drift_latest_title": "",
                    "drift_latest_url": "",
                    "drift_checked_at": now_iso,
                }

        row_out = entry.to_curated_dict()
        row_out["local_status"] = local_status
        row_out.update(drift_state)
        output_rows.append(row_out)

    return output_rows


def write_famous_frontiers_csv(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    _write_csv_atomic(path, FAMOUS_DATA_FIELDS, rows)


def write_excluded_and_claims_csv(path: Path, entries: Sequence[ExcludedClaim]) -> None:
    _write_csv_atomic(path, EXCLUDED_CLAIMS_FIELDS, [entry.to_dict() for entry in entries])
