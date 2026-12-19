#!/usr/bin/env python3
"""Check external registries, code search, and literature APIs for prior work on a scientific problem.

Queries thirteen public external surfaces (fifteen venues) before committing serious effort:
1. Upstream repository PRs, issues, and external proof/paper links in their comments
   (default: google-deepmind/formal-conjectures).
2. GitHub-wide repository, code, and issue/PR search across declarations, terms, and constants.
3. Palomar Registry API (data.palomar-registry.org).
4. LeftToSolve live APIs (lefttosolve.com/api/problems and /api/solved-elsewhere).
5. Erdős Problems registry (teorth/erdosproblems data/problems.yaml, when Erdős/OEIS IDs appear).
6. arXiv API (export.arxiv.org, with DataCite 10.48550 DOI registry fallback on HTTP 403/429).
7. OpenAlex Works API (api.openalex.org) for published non-arXiv literature.
8. Hexagon Math API (hexagonmath.org/api/v1/works) for AI-assisted and open-math preprints.
9. Zenodo API (zenodo.org/api/records, with DataCite 10.5281 DOI registry fallback on HTTP 403/429/502/503/504).
10. Is It Solved? search API (isitsolved.com/api/search) for real-time claims and status tracking.
11. QIQCOP Zoo live API (qiqc-op.com/api/index.json) for solved quantum-information / error-correction problems.
12. AIRR.SCIENCE archive index (airr.science/assets/search-index.json) for AI-assisted math, physics, and quantum preprints.
13. Watched live AI-science / Lean miner repositories (ETag-cached text indexes).

Zero hits means nothing matched the queried surfaces on the recorded date; it does not
prove a result is new.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
from email.utils import parsedate_to_datetime
import fcntl
import gzip
import hashlib
import html
import http.client
import json
import os
import queue
import re
import socket
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.request as _urllib_request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Callable, Sequence, TypeVar
from urllib.error import HTTPError, URLError
from urllib.parse import quote, quote_plus, urlsplit
from urllib.request import Request, urlopen

_STDLIB_URLOPEN = urlopen

DEFAULT_UPSTREAM_REPO = "google-deepmind/formal-conjectures"
PALOMAR_API_URL = "https://data.palomar-registry.org/api/v1/results"
LEFTTOSOLVE_API_BASE = "https://lefttosolve.com/api"
LEFTTOSOLVE_WEB_BASE = "https://lefttosolve.com"
ERDOSPROBLEMS_REPO = "teorth/erdosproblems"
ERDOSPROBLEMS_PATH = "data/problems.yaml"
ERDOSPROBLEMS_WEB_BASE = "https://www.erdosproblems.com"
ARXIV_API_URL = "https://export.arxiv.org/api/query"
DATACITE_API_URL = "https://api.datacite.org/dois"
ARXIV_DOI_PREFIX = "10.48550"
OPENALEX_API_URL = "https://api.openalex.org/works"
HEXAGON_API_URL = "https://hexagonmath.org/api/v1/works"
HEXAGON_SEARCH_MAX_BYTES = 45
ZENODO_API_URL = "https://zenodo.org/api/records"
ZENODO_DOI_PREFIX = "10.5281"
GITHUB_API_BASE = "https://api.github.com"
ISITSOLVED_API_URL = "https://isitsolved.com/api/search"
ISITSOLVED_BASE_URL = "https://isitsolved.com"
QIQCOP_API_URL = "https://qiqc-op.com/api/index.json"
QIQCOP_WEB_BASE = "https://qiqc-op.com"
AIRR_API_URL = "https://airr.science/assets/search-index.json"
AIRR_WEB_BASE = "https://airr.science"

WATCHED_MINER_REPOS: tuple[tuple[str, str], ...] = (
    ("kolinhuang0427/open-math-results", "README.md"),
    ("kolinhuang0427/open-conjectures", "README.md"),
    ("LuminaBench/solved-conjectures", "README.md"),
    ("openai/math", "CONTENTS.md"),
    ("jaakkokulhia/game-theory-pack", "README.md"),
    ("DanielZagaynov/lean-open-problems", "README.md"),
    ("ObuchiYuki/small-open-problems", "README.md"),
    ("xennygrimmato/math", "README.md"),
    ("mxym/math", "README.en.md"),
    ("anthropics/formal-math", "README.md"),
    ("aliuyar1234/verified-math-bounds", "README.md"),
    ("aliuyar1234/verified-combinatorics", "README.md"),
    ("gokhanmergen/agentic-information-theory", "README.md"),
    ("jpbruneton/open_quantum_problems", "app/data/contributions.js"),
    ("jpbruneton/open_quantum_problems", "app/data/lean-formulations.js"),
    ("cslib-community/cslib-frontier", "CslibFrontierResults.lean"),
    ("cslib-community/cslib-frontier", "results/README.md"),
    ("LeeMarshall1113/ai-math-results", "README.md"),
    ("valenvenk/solved-problems", "README.md"),
    ("lisresearchgroup/math-rsi", "README.md"),
    ("1337isnot1337/solved-conjectures", "CONTENTS.md"),
    ("Argus-AiTeam/argus-mathematics", "open-problems/README.md"),
    ("elder-plinius/V3R1T4S", "TROPHY_CASE.md"),
    ("ProgramComputer/open-math-research", "README.md"),
    ("Aafimalek/novel-discoveries", "README.md"),
    ("fortnow/AI-Papers", "2026-results.md"),
    ("MColbrook/AIM", "RESOLVED.md"),
)

ALL_VENUES: tuple[str, ...] = (
    "upstream_prs_issues",
    "github_issues",
    "github_repositories",
    "github_code",
    "palomar",
    "lefttosolve",
    "erdosproblems",
    "arxiv",
    "openalex",
    "hexagon",
    "zenodo",
    "isitsolved",
    "qiqcop",
    "airr",
    "live_miners",
)

INCOMPLETE_VENUE_STATUSES = frozenset({"error", "partial", "skipped"})

LEFTTOSOLVE_PROBLEMS_CACHE_TTL_SECONDS = 2 * 60
LEFTTOSOLVE_SOLVED_ELSEWHERE_CACHE_TTL_SECONDS = 15 * 60
ERDOSPROBLEMS_CACHE_TTL_SECONDS = 15 * 60
GITHUB_CACHE_TTL_SECONDS = 5 * 60
PALOMAR_CACHE_TTL_SECONDS = 5 * 60
ISITSOLVED_CACHE_TTL_SECONDS = 15 * 60
QIQCOP_CACHE_TTL_SECONDS = 15 * 60
AIRR_CACHE_TTL_SECONDS = 15 * 60
LIVE_MINERS_CACHE_TTL_SECONDS = 30 * 60
HEXAGON_CACHE_TTL_SECONDS = 2 * 60 * 60
ARXIV_CACHE_TTL_SECONDS = 6 * 60 * 60
ARXIV_REQUEST_DELAY_SECONDS = 3.0
ZENODO_CACHE_TTL_SECONDS = 6 * 60 * 60
ZENODO_REQUEST_DELAY_SECONDS = 2.0
OPENALEX_CACHE_TTL_SECONDS = 7 * 24 * 60 * 60
OPENALEX_FETCH_PER_PAGE = 25
_OPENALEX_MAX_BACKOFF_SECONDS = 24 * 60 * 60.0
DEFAULT_WALL_TIMEOUT_SECONDS = 60
LIVE_WALL_TIMEOUT_SECONDS = 25

ATOM_NS = {"atom": "http://www.w3.org/2005/Atom"}
URL_RE = re.compile(r"https?://[^\s<>\"'\)\]]+")
GITHUB_REPO_URL_RE = re.compile(
    r"https?://(?:www\.)?github\.com/([^/\s?#\"'<>]+)/([^/\s?#\"'<>]+)",
    re.IGNORECASE,
)


DEFAULT_LIMIT = 5


@dataclasses.dataclass(frozen=True)
class HttpResponse:
    status: int
    body: str
    headers: dict[str, str] = dataclasses.field(default_factory=dict)


Transport = Callable[[str, str, dict[str, str], int], HttpResponse]


@dataclasses.dataclass(frozen=True)
class PriorArtHit:
    venue: str
    query: str
    title: str
    url: str
    date: str | None = None
    summary: str = ""


@dataclasses.dataclass(frozen=True)
class VenueResult:
    venue: str
    status: str  # "ok" | "partial" | "error" | "skipped" | "not_applicable"
    queries_run: tuple[str, ...]
    hits: tuple[PriorArtHit, ...]
    error: str | None = None
    coverage: str | None = None
    fetched_at: str | None = None


@dataclasses.dataclass(frozen=True)
class PriorArtReport:
    checked_at: str
    upstream_repo: str
    queries: tuple[str, ...]
    declarations: tuple[str, ...]
    constants: tuple[str, ...]
    excluded_repos: tuple[str, ...]
    status: str  # "hits_found" | "none_found" | "incomplete" | "not_checked"
    venues: tuple[VenueResult, ...]
    limit: int = DEFAULT_LIMIT
    complete: bool = True
    excluded_source_repos: tuple[str, ...] = ()
    excluded_urls: tuple[str, ...] = ()
    note: str | None = None


def _create_connection_ipv4_first(
    address: tuple[str, int],
    timeout: float | None = socket._GLOBAL_DEFAULT_TIMEOUT,
    source_address: tuple[str, int] | None = None,
) -> socket.socket:
    """Connect preferring IPv4 to avoid slow/broken IPv6 stalls, falling back to IPv6."""
    host, port = address
    last_err: OSError | None = None
    for family in (socket.AF_INET, socket.AF_INET6):
        try:
            infos = socket.getaddrinfo(host, port, family, socket.SOCK_STREAM)
        except OSError as exc:
            last_err = exc
            continue
        for af, socktype, proto, _canonname, sockaddr in infos:
            sock: socket.socket | None = None
            try:
                sock = socket.socket(af, socktype, proto)
                if timeout is not socket._GLOBAL_DEFAULT_TIMEOUT:
                    sock.settimeout(timeout)
                if source_address:
                    sock.bind(source_address)
                sock.connect(sockaddr)
                return sock
            except OSError as exc:
                last_err = exc
                if sock is not None:
                    sock.close()
    if last_err is not None:
        raise last_err
    raise OSError(f"getaddrinfo returned no addresses for {host}:{port}")


class _IPv4FirstHTTPConnection(http.client.HTTPConnection):
    def __init__(self, *args: object, **kwargs: object) -> None:
        super().__init__(*args, **kwargs)  # type: ignore[arg-type]
        self._create_connection = _create_connection_ipv4_first  # type: ignore[assignment]


class _IPv4FirstHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, *args: object, **kwargs: object) -> None:
        super().__init__(*args, **kwargs)  # type: ignore[arg-type]
        self._create_connection = _create_connection_ipv4_first  # type: ignore[assignment]


class _IPv4HTTPHandler(_urllib_request.HTTPHandler):
    def http_open(self, req: Request) -> http.client.HTTPResponse:
        return self.do_open(_IPv4FirstHTTPConnection, req)  # type: ignore[return-value]


class _IPv4HTTPSHandler(_urllib_request.HTTPSHandler):
    def https_open(self, req: Request) -> http.client.HTTPResponse:
        return self.do_open(_IPv4FirstHTTPSConnection, req, context=self._context)  # type: ignore[return-value]


def _url_origin(url: str) -> tuple[str, str, int]:
    parts = urlsplit(url)
    scheme = (parts.scheme or "").lower()
    host = (parts.hostname or "").lower()
    try:
        port = parts.port
    except ValueError:
        port = None
    if port is None:
        port = 443 if scheme == "https" else 80
    return scheme, host, port


class _SafeRedirectHandler(_urllib_request.HTTPRedirectHandler):
    """Strip Authorization headers whenever a redirect crosses scheme/host/port origin."""

    def redirect_request(  # type: ignore[override]
        self,
        req: Request,
        fp: object,
        code: int,
        msg: str,
        headers: object,
        newurl: str,
    ) -> Request | None:
        new_req = super().redirect_request(req, fp, code, msg, headers, newurl)  # type: ignore[arg-type]
        if new_req is not None and _url_origin(req.full_url) != _url_origin(new_req.full_url):
            for hdr_name in list(new_req.headers.keys()):
                if hdr_name.lower() == "authorization":
                    del new_req.headers[hdr_name]
            for hdr_name in list(new_req.unredirected_hdrs.keys()):
                if hdr_name.lower() == "authorization":
                    del new_req.unredirected_hdrs[hdr_name]
        return new_req


_IPV4_OPENER = _urllib_request.build_opener(
    _IPv4HTTPHandler(), _IPv4HTTPSHandler(), _SafeRedirectHandler()
)


def _extract_response_headers(resp: object) -> dict[str, str]:
    raw_headers = getattr(resp, "headers", None)
    if raw_headers is None or not hasattr(raw_headers, "get"):
        return {}
    out: dict[str, str] = {}
    for key in (
        "etag",
        "retry-after",
        "x-ratelimit-remaining",
        "x-ratelimit-reset",
        "x-ratelimit-limit-usd",
        "x-ratelimit-remaining-usd",
        "x-ratelimit-cost-usd",
        "x-ratelimit-cost-required-usd",
        "x-ratelimit-prepaid-remaining-usd",
    ):
        val = raw_headers.get(key)
        if isinstance(val, str) and val.strip():
            out[key] = val.strip()
    return out


def default_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> HttpResponse:
    req = Request(url, method=method)
    has_accept_encoding = False
    for k, v in headers.items():
        if k.lower() == "accept-encoding":
            has_accept_encoding = True
        if k.lower() == "authorization":
            req.add_unredirected_header(k, v)
        else:
            req.add_header(k, v)
    if not has_accept_encoding:
        req.add_header("Accept-Encoding", "gzip")
    try:
        try:
            if urlopen is _STDLIB_URLOPEN:
                response = _IPV4_OPENER.open(req, timeout=timeout)
            else:
                response = urlopen(req, timeout=timeout)
        except HTTPError as exc:
            response = exc
        with response as resp:
            resp_headers = _extract_response_headers(resp)
            if method == "HEAD" or int(resp.status) == 304:
                body = ""
            elif isinstance(resp, HTTPError):
                if int(resp.status) == 429:
                    try:
                        raw_bytes = resp.read(4096) or b""
                        raw_hdrs = getattr(resp, "headers", None)
                        encoding = (
                            str(raw_hdrs.get("Content-Encoding") or raw_hdrs.get("content-encoding") or "").strip().lower()
                            if raw_hdrs is not None and hasattr(raw_hdrs, "get")
                            else ""
                        )
                        if encoding == "gzip" and raw_bytes:
                            raw_bytes = gzip.decompress(raw_bytes)
                        body = raw_bytes.decode("utf-8", errors="replace")
                    except (OSError, ValueError, EOFError):
                        body = ""
                else:
                    body = ""
            else:
                raw_bytes = resp.read()
                raw_hdrs = getattr(resp, "headers", None)
                encoding = (
                    str(raw_hdrs.get("Content-Encoding") or raw_hdrs.get("content-encoding") or "").strip().lower()
                    if raw_hdrs is not None and hasattr(raw_hdrs, "get")
                    else ""
                )
                if encoding == "gzip" and raw_bytes:
                    raw_bytes = gzip.decompress(raw_bytes)
                body = raw_bytes.decode("utf-8", errors="replace")
            return HttpResponse(status=int(resp.status), body=body, headers=resp_headers)
    except (URLError, TimeoutError, http.client.HTTPException, OSError, EOFError) as exc:
        raise RuntimeError(f"network error ({type(exc).__name__})") from exc


def _safe_int(value: object, default: int = 0) -> int:
    if value is None or isinstance(value, bool):
        return default
    if isinstance(value, int):
        return value
    try:
        return int(str(value).strip())
    except (ValueError, TypeError):
        return default


def _is_github_rate_limited(status: int, headers: dict[str, str] | None) -> bool:
    if status == 429:
        return True
    if status == 403 and headers and headers.get("x-ratelimit-remaining", "").strip() == "0":
        return True
    return False


def _utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _effective_timeout(timeout: int, deadline: float | None) -> int | None:
    if deadline is None:
        return max(1, int(timeout))
    remaining = deadline - time.monotonic()
    if remaining <= 0.5:
        return None
    return max(1, min(int(timeout), int(remaining)))


def _normalize_url(url: str) -> str:
    cleaned = url.strip().split("#", 1)[0].rstrip("/")
    return cleaned.lower()


def _format_http_error(status: int, query: str) -> str:
    if status == 401:
        return f"HTTP 401 (unauthorized) for {query}"
    if status == 403:
        return f"HTTP 403 (forbidden or rate-limited) for {query}"
    if status == 429:
        return f"HTTP 429 (rate-limited) for {query}"
    return f"HTTP {status} for {query}"


def _resolve_github_token(explicit_token: str | None) -> str | None:
    if explicit_token is not None:
        return explicit_token or None
    env_token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if env_token:
        return env_token
    try:
        proc = subprocess.run(
            ["gh", "auth", "token"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    token = proc.stdout.strip()
    return token or None


def _dedupe_preserve(values: list[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for raw in values:
        item = raw.strip()
        if item and item not in seen:
            seen.add(item)
            out.append(item)
    return out


def _github_headers(token: str | None) -> dict[str, str]:
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "truth-mines-prior-art-checker",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    return headers


def _extract_repo_from_github_url(url: str) -> str | None:
    m = re.match(r"https?://github\.com/([^/]+/[^/]+)/", url)
    return m.group(1).lower() if m else None


def _extract_external_comment_links(body: str, repo_label: str) -> list[str]:
    """Return external URLs mentioned in a PR/issue comment (including forks of repo_label)."""
    own_repo = repo_label.lower().strip()
    links: list[str] = []
    seen: set[str] = set()
    for raw in URL_RE.findall(body or ""):
        cleaned = raw.rstrip(".,;:)`]>*_")
        if not cleaned or cleaned in seen:
            continue
        parts = urlsplit(cleaned)
        host = (parts.hostname or "").lower()
        path = (parts.path or "").lower()
        if host in {"github.com", "www.github.com"} and (
            path == "/notifications" or path.startswith("/notifications/")
        ):
            continue
        m = re.match(r"https?://github\.com/([^/]+/[^/]+)(?:/|$)", cleaned, re.IGNORECASE)
        if m:
            if m.group(1).lower() == own_repo:
                continue
        seen.add(cleaned)
        links.append(cleaned)
    return links


def _is_private_github_item(item: dict[str, object]) -> bool:
    if bool(item.get("private")):
        return True
    repo = item.get("repository")
    if isinstance(repo, dict) and bool(repo.get("private")):
        return True
    return False


def _strip_github_search_private(parsed: object) -> dict[str, object]:
    assert isinstance(parsed, dict)
    raw_items = parsed.get("items")
    public_items = [
        it
        for it in (raw_items if isinstance(raw_items, list) else [])
        if isinstance(it, dict) and not _is_private_github_item(it)
    ]
    return {
        "incomplete_results": bool(parsed.get("incomplete_results")),
        "items": public_items,
    }


def _strip_github_code_private(parsed: object) -> dict[str, object]:
    assert isinstance(parsed, dict)
    out = _strip_github_search_private(parsed)
    out["total_count"] = _safe_int(parsed.get("total_count"))
    return out


def _check_github_issues_venue(
    venue: str,
    terms: list[str],
    *,
    repo_scope: str | None,
    excluded_repos: set[str],
    excluded_urls: set[str] | None = None,
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
    inspect_comments: bool = False,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue=venue, status="skipped", queries_run=(), hits=())
    headers = _github_headers(token)
    norm_excluded_urls = {_normalize_url(u) for u in (excluded_urls or set()) if u.strip()}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    inspected_threads: set[tuple[str, int]] = set()
    errors: list[str] = []
    timed_out = False
    succeeded = 0
    latest_fetched_at: str | None = None
    comments_backed_off = False

    for term in terms:
        q = f'repo:{repo_scope} "{term}" is:public' if repo_scope else f'"{term}" is:public'
        queries_run.append(q)
        res = _fetch_cached_json(
            url=f"{GITHUB_API_BASE}/search/issues?q={quote_plus(q)}&per_page={limit}",
            headers=headers,
            bucket=venue,
            cache_key=f"v2:{repo_scope or '*'}:{limit}:{q}",
            ttl_seconds=GITHUB_CACHE_TTL_SECONDS,
            label=q,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            backoff_key="github_search_issues",
            rate_limit_fn=_is_github_rate_limited,
            expected_type=dict,
            transform=_strip_github_search_private,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {q}")
            if res.timed_out:
                timed_out = True
                break
            if res.rate_limited:
                break
            continue

        data = res.data
        latest_fetched_at = res.fetched_at or latest_fetched_at
        succeeded += 1
        if bool(data.get("incomplete_results")):
            errors.append(f"GitHub returned incomplete search results for {q}")
        raw_data_items = data.get("items")
        items = raw_data_items if isinstance(raw_data_items, list) else []
        for item in items:
            if not isinstance(item, dict) or _is_private_github_item(item):
                continue
            html_url = str(item.get("html_url") or "")
            if html_url and _normalize_url(html_url) in norm_excluded_urls:
                continue
            item_repo = _extract_repo_from_github_url(html_url)
            if item_repo and item_repo in excluded_repos:
                continue
            kind = "PR" if "pull_request" in item else "issue"
            state = str(item.get("state") or "")
            comments = _safe_int(item.get("comments"))
            number = item.get("number")
            title = str(item.get("title") or "")
            created = str(item.get("created_at") or "")[:10] or None
            repo_label = item_repo or (repo_scope or "")
            if html_url not in hits_by_url:
                hits_by_url[html_url] = PriorArtHit(
                    venue=venue,
                    query=q,
                    title=f"{repo_label}#{number} [{kind}/{state}] {title}",
                    url=html_url,
                    date=created,
                    summary=f"comments={comments}",
                )
            if inspect_comments and comments > 0 and repo_label and isinstance(number, int) and not comments_backed_off:
                thread_key = (repo_label.lower(), number)
                if thread_key in inspected_threads:
                    continue
                inspected_threads.add(thread_key)
                comment_per_page = min(30, max(limit, 10))
                c_res = _fetch_cached_json(
                    url=(
                        f"{GITHUB_API_BASE}/repos/{repo_label}/issues/{number}/comments"
                        f"?per_page={comment_per_page}"
                    ),
                    headers=headers,
                    bucket=f"{venue}_comments",
                    cache_key=f"{repo_label.lower()}#{number}:{comment_per_page}",
                    ttl_seconds=GITHUB_CACHE_TTL_SECONDS,
                    label=f"{repo_label}#{number} comments",
                    timeout=timeout,
                    transport=transport,
                    cache_dir=cache_dir,
                    deadline=deadline,
                    backoff_key="github_api_core",
                    rate_limit_fn=_is_github_rate_limited,
                    expected_type=list,
                )
                if c_res.error is not None or not isinstance(c_res.data, list):
                    errors.append(c_res.error or f"failed to fetch {repo_label}#{number} comments")
                    if c_res.timed_out:
                        timed_out = True
                        break
                    if c_res.rate_limited:
                        comments_backed_off = True
                    continue
                for comment in c_res.data:
                    if not isinstance(comment, dict):
                        continue
                    ext_links = [
                        u
                        for u in _extract_external_comment_links(str(comment.get("body") or ""), repo_label)
                        if _normalize_url(u) not in norm_excluded_urls
                    ]
                    if not ext_links:
                        continue
                    c_url = str(comment.get("html_url") or "")
                    if not c_url or c_url in hits_by_url or _normalize_url(c_url) in norm_excluded_urls:
                        continue
                    author = str((comment.get("user") or {}).get("login") or "unknown")
                    c_date = str(comment.get("created_at") or "")[:10] or None
                    hits_by_url[c_url] = PriorArtHit(
                        venue=venue,
                        query=q,
                        title=f"{repo_label}#{number} comment by @{author}",
                        url=c_url,
                        date=c_date,
                        summary=f"links={', '.join(ext_links[:3])}",
                    )
        if timed_out:
            break

    hits = tuple(hits_by_url.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue=venue,
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
        fetched_at=latest_fetched_at,
    )


def _repo_fallback_tokens(term: str) -> list[str]:
    return [tok for tok in re.findall(r"[A-Za-z0-9]+", term) if len(tok) >= 2 or tok.isdigit()]


def _check_github_repositories(
    terms: list[str],
    *,
    excluded_repos: set[str],
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    venue = "github_repositories"
    if not terms:
        return VenueResult(venue=venue, status="skipped", queries_run=(), hits=())
    headers = _github_headers(token)
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    rate_limited = False
    succeeded = 0
    latest_fetched_at: str | None = None

    def run_repo_query(q: str) -> tuple[list[dict[str, object]] | None, bool]:
        nonlocal timed_out, rate_limited, latest_fetched_at
        queries_run.append(q)
        res = _fetch_cached_json(
            url=f"{GITHUB_API_BASE}/search/repositories?q={quote_plus(q)}&sort=updated&per_page={limit}",
            headers=headers,
            bucket=venue,
            cache_key=f"v3:{limit}:{q}",
            ttl_seconds=GITHUB_CACHE_TTL_SECONDS,
            label=q,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            backoff_key="github_search_repos",
            rate_limit_fn=_is_github_rate_limited,
            expected_type=dict,
            transform=_strip_github_search_private,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {q}")
            if res.timed_out:
                timed_out = True
            if res.rate_limited:
                rate_limited = True
            return None, False

        data = res.data
        latest_fetched_at = res.fetched_at or latest_fetched_at
        incomplete = bool(data.get("incomplete_results"))
        if incomplete:
            errors.append(f"GitHub returned incomplete search results for {q}")
        raw_items = data.get("items")
        items = [
            it
            for it in (raw_items if isinstance(raw_items, list) else [])
            if isinstance(it, dict) and not _is_private_github_item(it)
        ]
        for item in items:
            name = str(item.get("full_name") or "")
            html_url = str(item.get("html_url") or "")
            if not name or not html_url or name.lower() in excluded_repos or html_url in hits_by_url:
                continue
            hits_by_url[html_url] = PriorArtHit(
                venue=venue,
                query=q,
                title=name,
                url=html_url,
                date=str(item.get("created_at") or "")[:10] or None,
                summary=str(item.get("description") or ""),
            )
        return items, incomplete

    for term in terms:
        q = f'"{term}" in:name,description,readme is:public'
        items, incomplete = run_repo_query(q)
        if timed_out or rate_limited:
            break
        if items is None:
            continue
        succeeded += 1
        if not items and not incomplete:
            fallback_tokens = _repo_fallback_tokens(term)
            if len(fallback_tokens) >= 2:
                q_fallback = f"{' '.join(fallback_tokens)} in:name,description,readme is:public"
                run_repo_query(q_fallback)
                if timed_out or rate_limited:
                    break

    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue=venue,
        status=status,
        queries_run=tuple(queries_run),
        hits=tuple(hits_by_url.values()),
        error="; ".join(errors) if errors else None,
        fetched_at=latest_fetched_at,
    )


def _check_github_code(
    terms: list[str],
    *,
    excluded_repos: set[str],
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="github_code", status="skipped", queries_run=(), hits=())
    if not token:
        return VenueResult(
            venue="github_code",
            status="skipped",
            queries_run=(),
            hits=(),
            error="GitHub code search requires GH_TOKEN, GITHUB_TOKEN, or gh auth login",
        )
    headers = _github_headers(token)
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0
    latest_fetched_at: str | None = None

    for term in terms:
        q = f'"{term}"'
        queries_run.append(q)
        res = _fetch_cached_json(
            url=f"{GITHUB_API_BASE}/search/code?q={quote_plus(q)}&per_page={limit}",
            headers=headers,
            bucket="github_code",
            cache_key=f"v2:{limit}:{q}",
            ttl_seconds=GITHUB_CACHE_TTL_SECONDS,
            label=q,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            backoff_key="github_search_code",
            rate_limit_fn=_is_github_rate_limited,
            expected_type=dict,
            transform=_strip_github_code_private,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {q}")
            if res.timed_out:
                timed_out = True
                break
            if res.rate_limited:
                break
            continue

        data = res.data
        latest_fetched_at = res.fetched_at or latest_fetched_at
        succeeded += 1
        if bool(data.get("incomplete_results")):
            errors.append(f"GitHub returned incomplete search results for {q}")
        total = _safe_int(data.get("total_count"))
        raw_data_items = data.get("items")
        items = raw_data_items if isinstance(raw_data_items, list) else []
        for item in items:
            if not isinstance(item, dict) or _is_private_github_item(item):
                continue
            repo_obj = item.get("repository")
            repo_full = str(repo_obj.get("full_name") or "") if isinstance(repo_obj, dict) else ""
            if repo_full.lower() in excluded_repos:
                continue
            html_url = str(item.get("html_url") or "")
            if not html_url or html_url in hits_by_url:
                continue
            path = str(item.get("path") or "")
            hits_by_url[html_url] = PriorArtHit(
                venue="github_code",
                query=q,
                title=f"{repo_full}: {path}",
                url=html_url,
                summary=f"total_matches={total}",
            )

    hits = tuple(hits_by_url.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue="github_code",
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
        fetched_at=latest_fetched_at,
    )


def _check_palomar(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="palomar", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_id: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0
    latest_fetched_at: str | None = None

    for term in terms:
        queries_run.append(term)
        res = _fetch_cached_json(
            url=f"{PALOMAR_API_URL}?q={quote_plus(term)}",
            headers=headers,
            bucket="palomar",
            cache_key=f"{limit}:{term}",
            ttl_seconds=PALOMAR_CACHE_TTL_SECONDS,
            label=term,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            expected_type=dict,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {term}")
            if res.timed_out:
                timed_out = True
                break
            continue

        data = res.data
        latest_fetched_at = res.fetched_at or latest_fetched_at
        succeeded += 1
        raw_entries = data.get("entries")
        entries_list = raw_entries if isinstance(raw_entries, list) else []
        for entry in entries_list[:limit]:
            if not isinstance(entry, dict):
                continue
            entry_id = str(entry.get("id") or "")
            if not entry_id or entry_id in hits_by_id:
                continue
            source = entry.get("source")
            repo = str(source.get("repository") or "") if isinstance(source, dict) else ""
            entry_url = (
                f"https://github.com/{repo}"
                if repo
                else f"https://data.palomar-registry.org/{entry.get('path', '')}"
            )
            title = str(entry.get("title") or entry_id)
            published = str(entry.get("published_at") or "")[:10] or None
            formalization = entry.get("formalization")
            raw_thms = formalization.get("theorem_names") if isinstance(formalization, dict) else None
            thms = [str(t) for t in raw_thms if isinstance(t, str)] if isinstance(raw_thms, list) else []
            summary = f"id={entry_id}" + (f" theorems={','.join(thms[:3])}" if thms else "")
            hits_by_id[entry_id] = PriorArtHit(
                venue="palomar",
                query=term,
                title=title,
                url=entry_url,
                date=published,
                summary=summary,
            )

    hits = tuple(hits_by_id.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue="palomar",
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
        fetched_at=latest_fetched_at,
    )


def _matches_override_term(term: str, haystack: str) -> bool:
    if re.fullmatch(r"\d+", term):
        return bool(re.search(rf"(?<!\d){re.escape(term)}(?!\d)", haystack))
    return term.lower() in haystack.lower()


def _default_cache_dir() -> Path:
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg) if xdg else Path.home() / ".cache"
    return base / "truth-mines" / "prior-art"


def _cache_path(cache_dir: Path, bucket: str, key: str) -> Path:
    digest = hashlib.sha256(key.encode("utf-8")).hexdigest()
    return cache_dir / bucket / f"{digest}.json"


def _cache_read_entry(
    cache_dir: Path | None, bucket: str, key: str, ttl_seconds: int
) -> tuple[str | None, str | None, str | None, bool]:
    """Return (body, etag, fetched_at, is_fresh). Uses file mtime for TTL freshness."""
    if cache_dir is None:
        return None, None, None, False
    path = _cache_path(cache_dir, bucket, key)
    try:
        st = path.stat()
        raw = path.read_text(encoding="utf-8")
    except OSError:
        return None, None, None, False
    is_fresh = ttl_seconds > 0 and (time.time() - st.st_mtime <= ttl_seconds)
    mtime_iso = dt.datetime.fromtimestamp(st.st_mtime, tz=dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        parsed = json.loads(raw)
    except json.JSONDecodeError:
        return raw, None, mtime_iso, is_fresh
    if isinstance(parsed, dict) and parsed.get("__cache_envelope__") == 1 and isinstance(parsed.get("body"), str):
        etag = parsed.get("etag") if isinstance(parsed.get("etag"), str) else None
        fetched_at = parsed.get("fetched_at") if isinstance(parsed.get("fetched_at"), str) else mtime_iso
        return parsed["body"], etag, fetched_at, is_fresh
    return raw, None, mtime_iso, is_fresh


def _cache_write_entry(
    cache_dir: Path | None,
    bucket: str,
    key: str,
    body: str,
    *,
    etag: str | None = None,
    fetched_at: str | None = None,
) -> str:
    ts = fetched_at or _utc_now_iso()
    if cache_dir is None:
        return ts
    path = _cache_path(cache_dir, bucket, key)
    envelope = {
        "__cache_envelope__": 1,
        "fetched_at": ts,
        "etag": etag,
        "body": body,
    }
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}.{threading.get_ident()}.tmp")
        tmp.write_text(json.dumps(envelope, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, path)
    except OSError:
        pass
    return ts


def _cache_read(cache_dir: Path | None, bucket: str, key: str, ttl_seconds: int) -> str | None:
    if cache_dir is None or ttl_seconds <= 0:
        return None
    body, _, _, is_fresh = _cache_read_entry(cache_dir, bucket, key, ttl_seconds)
    return body if is_fresh else None


def _cache_write(cache_dir: Path | None, bucket: str, key: str, body: str) -> None:
    _cache_write_entry(cache_dir, bucket, key, body)


_PROCESS_BACKOFF_SECONDS = 300.0
_MAX_BACKOFF_SECONDS = 3600.0
_BACKOFF_LOCK = threading.Lock()
_PROCESS_BACKOFF_UNTIL: dict[str, float] = {}
_PROCESS_BACKOFF_EPOCH: dict[str, float] = {}
_PROCESS_BACKOFF_REASON: dict[str, str | None] = {}
_UNSET_BACKOFF_DIR = object()


def _is_openalex_budget_exhausted(
    headers: dict[str, str] | None, response_body: str = ""
) -> tuple[bool, str | None]:
    reason: str | None = None
    if response_body:
        try:
            parsed = json.loads(response_body)
            if isinstance(parsed, dict):
                raw_reason = parsed.get("reason")
                if isinstance(raw_reason, str) and raw_reason.strip():
                    reason = raw_reason.strip().lower()
        except (json.JSONDecodeError, ValueError):
            pass
    if reason and ("daily" in reason or "budget" in reason):
        return True, reason
    if headers:
        rem_raw = headers.get("x-ratelimit-remaining-usd", "").strip()
        req_raw = headers.get("x-ratelimit-cost-required-usd", "").strip()
        if rem_raw and req_raw:
            try:
                if float(rem_raw) < float(req_raw):
                    return True, reason or "daily_budget"
            except ValueError:
                pass
    return False, reason


def _parse_retry_after(
    headers: dict[str, str] | None,
    default_seconds: float = _PROCESS_BACKOFF_SECONDS,
    *,
    max_backoff_seconds: float = _MAX_BACKOFF_SECONDS,
    response_body: str = "",
) -> float:
    if not headers:
        return default_seconds
    retry_after = headers.get("retry-after", "").strip()
    if retry_after:
        try:
            return max(5.0, min(max_backoff_seconds, float(retry_after)))
        except ValueError:
            try:
                parsed_dt = parsedate_to_datetime(retry_after)
                if parsed_dt.tzinfo is None:
                    parsed_dt = parsed_dt.replace(tzinfo=dt.timezone.utc)
                delta = (parsed_dt - dt.datetime.now(dt.timezone.utc)).total_seconds()
                if delta > 0:
                    return max(5.0, min(max_backoff_seconds, delta))
            except (TypeError, ValueError, OverflowError):
                pass
    budget_exhausted, _ = _is_openalex_budget_exhausted(headers, response_body)
    if headers.get("x-ratelimit-remaining", "").strip() == "0" or budget_exhausted:
        reset_raw = headers.get("x-ratelimit-reset", "").strip()
        if reset_raw:
            try:
                reset_val = float(reset_raw)
                delta = reset_val - time.time() if reset_val >= 1_000_000_000.0 else reset_val
                if delta > 0:
                    return max(5.0, min(max_backoff_seconds, delta))
            except ValueError:
                pass
    return default_seconds


def _get_process_backoff_info(
    key: str, cache_dir: Path | None = None
) -> tuple[bool, float | None, str | None]:
    now_mono = time.monotonic()
    with _BACKOFF_LOCK:
        if now_mono < _PROCESS_BACKOFF_UNTIL.get(key, 0.0):
            return True, _PROCESS_BACKOFF_EPOCH.get(key), _PROCESS_BACKOFF_REASON.get(key)
    if cache_dir is not None:
        path = _cache_path(cache_dir, "backoff", key)
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
            until_epoch = float(payload.get("until") or 0.0)
            if time.time() < until_epoch:
                raw_reason = payload.get("reason")
                reason = raw_reason if isinstance(raw_reason, str) and raw_reason else None
                return True, until_epoch, reason
        except (OSError, ValueError, TypeError, json.JSONDecodeError):
            pass
    return False, None, None


def _is_process_backed_off(key: str, cache_dir: Path | None = None) -> bool:
    backed_off, _, _ = _get_process_backoff_info(key, cache_dir)
    return backed_off


def _set_process_backoff(
    key: str,
    seconds: float = _PROCESS_BACKOFF_SECONDS,
    *,
    cache_dir: Path | None = None,
    max_backoff_seconds: float = _MAX_BACKOFF_SECONDS,
    reason: str | None = None,
) -> None:
    clamped = max(0.0, min(max_backoff_seconds, seconds))
    until_mono = time.monotonic() + clamped
    until_epoch = time.time() + clamped
    with _BACKOFF_LOCK:
        if until_mono > _PROCESS_BACKOFF_UNTIL.get(key, 0.0):
            _PROCESS_BACKOFF_UNTIL[key] = until_mono
            _PROCESS_BACKOFF_EPOCH[key] = until_epoch
            _PROCESS_BACKOFF_REASON[key] = reason
    if cache_dir is not None and clamped > 0:
        backoff_dir = cache_dir / "backoff"
        path = _cache_path(cache_dir, "backoff", key)
        lock_path = backoff_dir / ".lock"
        try:
            backoff_dir.mkdir(parents=True, exist_ok=True)
            with open(lock_path, "a+", encoding="utf-8") as lock_file:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
                try:
                    existing_until = 0.0
                    if path.exists():
                        try:
                            existing_until = float(json.loads(path.read_text(encoding="utf-8")).get("until") or 0.0)
                        except (OSError, ValueError, TypeError, json.JSONDecodeError):
                            existing_until = 0.0
                    if until_epoch > existing_until:
                        tmp = path.with_suffix(f".{os.getpid()}.{threading.get_ident()}.tmp")
                        payload_obj: dict[str, object] = {"key": key, "until": until_epoch}
                        if reason:
                            payload_obj["reason"] = reason
                        tmp.write_text(json.dumps(payload_obj), encoding="utf-8")
                        os.replace(tmp, path)
                finally:
                    fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)
        except OSError:
            pass


def _reset_process_backoffs() -> None:
    with _BACKOFF_LOCK:
        _PROCESS_BACKOFF_UNTIL.clear()
        _PROCESS_BACKOFF_EPOCH.clear()
        _PROCESS_BACKOFF_REASON.clear()


@dataclasses.dataclass(frozen=True)
class _CachedFetchResult:
    body: str | None = None
    data: object = None
    fetched_at: str | None = None
    error: str | None = None
    timed_out: bool = False
    rate_limited: bool = False
    not_found: bool = False
    response_headers: dict[str, str] = dataclasses.field(default_factory=dict)
    http_status: int | None = None
    from_cache: bool = False
    rate_limit_reason: str | None = None


def _fetch_cached_text(
    *,
    url: str,
    headers: dict[str, str],
    bucket: str,
    cache_key: str,
    ttl_seconds: int,
    label: str,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None,
    backoff_dir: Path | None | object = _UNSET_BACKOFF_DIR,
    deadline: float | None = None,
    backoff_key: str | None = None,
    use_etag: bool = False,
    allow_404: bool = False,
    label_timeout: bool = False,
    label_network_error: bool = False,
    lock_fetch: bool = False,
    rate_limit_fn: Callable[[int, dict[str, str]], bool] | None = None,
    backoff_seconds_fn: Callable[[HttpResponse], tuple[float, float, str | None]] | None = None,
    validate_and_serialize: Callable[[str], tuple[object, str]] | None = None,
) -> _CachedFetchResult:
    effective_backoff_dir: Path | None = cache_dir if backoff_dir is _UNSET_BACKOFF_DIR else backoff_dir  # type: ignore[assignment]

    def _try_fresh_cache() -> tuple[_CachedFetchResult | None, str | None, str | None]:
        cached_body, cached_etag, cached_at, is_fresh = _cache_read_entry(
            cache_dir, bucket, cache_key, ttl_seconds
        )
        if is_fresh and cached_body is not None:
            if validate_and_serialize is None:
                return (
                    _CachedFetchResult(
                        body=cached_body,
                        data=cached_body,
                        fetched_at=cached_at,
                        http_status=200,
                        from_cache=True,
                    ),
                    cached_body,
                    cached_etag,
                )
            try:
                cached_data, _ = validate_and_serialize(cached_body)
                return (
                    _CachedFetchResult(
                        body=cached_body,
                        data=cached_data,
                        fetched_at=cached_at,
                        http_status=200,
                        from_cache=True,
                    ),
                    cached_body,
                    cached_etag,
                )
            except (json.JSONDecodeError, ValueError):
                pass
        return None, cached_body, cached_etag

    fresh_res, cached_body, cached_etag = _try_fresh_cache()
    if fresh_res is not None:
        return fresh_res

    def _do_network_fetch(cur_cached_body: str | None, cur_cached_etag: str | None) -> _CachedFetchResult:
        use_backoff = backoff_key is not None and transport is default_transport
        if use_backoff and backoff_key is not None:
            backed_off, until_epoch, bo_reason = _get_process_backoff_info(backoff_key, effective_backoff_dir)
            if backed_off:
                detail = "backoff"
                if bo_reason or until_epoch:
                    parts: list[str] = ["backoff"]
                    if bo_reason:
                        parts.append(bo_reason)
                    if until_epoch:
                        until_iso = dt.datetime.fromtimestamp(until_epoch, tz=dt.timezone.utc).strftime(
                            "%Y-%m-%dT%H:%M:%SZ"
                        )
                        parts.append(f"until {until_iso}")
                    detail = "; ".join(parts)
                return _CachedFetchResult(
                    error=f"HTTP 429 for {label} ({detail})",
                    rate_limited=True,
                    http_status=429,
                    rate_limit_reason=bo_reason,
                )

        req_timeout = _effective_timeout(timeout, deadline)
        if req_timeout is None:
            err_msg = f"{label}: wall-clock timeout exceeded" if label_timeout else "wall-clock timeout exceeded"
            return _CachedFetchResult(error=err_msg, timed_out=True)

        req_headers = dict(headers)
        if use_etag and cur_cached_etag and cur_cached_body is not None:
            req_headers["If-None-Match"] = cur_cached_etag

        try:
            resp = transport("GET", url, req_headers, req_timeout)
        except RuntimeError as exc:
            err_msg = f"{label}: {exc}" if label_network_error else str(exc)
            return _CachedFetchResult(error=err_msg, http_status=0)

        if use_etag and resp.status == 304 and cur_cached_body is not None:
            if validate_and_serialize is not None:
                try:
                    cached_data, _ = validate_and_serialize(cur_cached_body)
                except json.JSONDecodeError as exc:
                    return _CachedFetchResult(
                        error=f"JSON parse error for {label} cache: {type(exc).__name__}",
                        response_headers=resp.headers,
                        http_status=resp.status,
                    )
                except ValueError as exc:
                    return _CachedFetchResult(
                        error=str(exc),
                        response_headers=resp.headers,
                        http_status=resp.status,
                    )
            else:
                cached_data = cur_cached_body
            refreshed_at = _cache_write_entry(
                cache_dir, bucket, cache_key, cur_cached_body, etag=resp.headers.get("etag") or cur_cached_etag
            )
            return _CachedFetchResult(
                body=cur_cached_body,
                data=cached_data,
                fetched_at=refreshed_at,
                response_headers=resp.headers,
                http_status=resp.status,
                from_cache=True,
            )

        if allow_404 and resp.status == 404:
            return _CachedFetchResult(
                not_found=True,
                response_headers=resp.headers,
                http_status=resp.status,
            )

        if resp.status != 200:
            rl_check = rate_limit_fn or (lambda status, _hdrs: status == 429)
            is_rl = rl_check(resp.status, resp.headers)
            bo_reason: str | None = None
            if is_rl:
                if backoff_seconds_fn is not None:
                    bo_sec, bo_max, bo_reason = backoff_seconds_fn(resp)
                else:
                    bo_sec = _parse_retry_after(resp.headers, response_body=resp.body)
                    bo_max = _MAX_BACKOFF_SECONDS
                    bo_reason = None
                if use_backoff and backoff_key is not None:
                    _set_process_backoff(
                        backoff_key,
                        bo_sec,
                        cache_dir=effective_backoff_dir,
                        max_backoff_seconds=bo_max,
                        reason=bo_reason,
                    )
            return _CachedFetchResult(
                error=_format_http_error(resp.status, label),
                rate_limited=is_rl,
                response_headers=resp.headers,
                http_status=resp.status,
                rate_limit_reason=bo_reason,
            )

        body_to_cache = resp.body
        parsed_data: object = resp.body
        if validate_and_serialize is not None:
            try:
                parsed_data, body_to_cache = validate_and_serialize(resp.body)
            except json.JSONDecodeError as exc:
                return _CachedFetchResult(
                    error=f"JSON parse error for {label}: {type(exc).__name__}",
                    response_headers=resp.headers,
                    http_status=resp.status,
                )
            except ValueError as exc:
                return _CachedFetchResult(
                    error=str(exc),
                    response_headers=resp.headers,
                    http_status=resp.status,
                )

        fetched_at = _cache_write_entry(
            cache_dir,
            bucket,
            cache_key,
            body_to_cache,
            etag=resp.headers.get("etag") if use_etag else None,
        )
        return _CachedFetchResult(
            body=body_to_cache,
            data=parsed_data,
            fetched_at=fetched_at,
            response_headers=resp.headers,
            http_status=resp.status,
        )

    if lock_fetch and cache_dir is not None:
        lock_dir = cache_dir / bucket / ".locks"
        lock_digest = hashlib.sha256(cache_key.encode("utf-8")).hexdigest()[:16]
        lock_path = lock_dir / f"{lock_digest}.lock"
        try:
            lock_dir.mkdir(parents=True, exist_ok=True)
            with open(lock_path, "a+", encoding="utf-8") as lock_file:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
                try:
                    fresh_res, cached_body, cached_etag = _try_fresh_cache()
                    if fresh_res is not None:
                        return fresh_res
                    return _do_network_fetch(cached_body, cached_etag)
                finally:
                    fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)
        except OSError:
            pass

    return _do_network_fetch(cached_body, cached_etag)


def _fetch_cached_json(
    *,
    url: str,
    headers: dict[str, str],
    bucket: str,
    cache_key: str,
    ttl_seconds: int,
    label: str,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None,
    backoff_dir: Path | None | object = _UNSET_BACKOFF_DIR,
    deadline: float | None = None,
    backoff_key: str | None = None,
    use_etag: bool = False,
    allow_404: bool = False,
    label_timeout: bool = False,
    label_network_error: bool = False,
    lock_fetch: bool = False,
    rate_limit_fn: Callable[[int, dict[str, str]], bool] | None = None,
    backoff_seconds_fn: Callable[[HttpResponse], tuple[float, float, str | None]] | None = None,
    expected_type: type = dict,
    transform: Callable[[object], object] | None = None,
) -> _CachedFetchResult:
    def _validate(raw_body: str) -> tuple[object, str]:
        parsed = json.loads(raw_body)
        if not isinstance(parsed, expected_type):
            raise ValueError(f"JSON parse error for {label}: expected {expected_type.__name__}")
        if transform is not None:
            transformed = transform(parsed)
            return transformed, json.dumps(transformed, ensure_ascii=False)
        return parsed, raw_body

    return _fetch_cached_text(
        url=url,
        headers=headers,
        bucket=bucket,
        cache_key=cache_key,
        ttl_seconds=ttl_seconds,
        label=label,
        timeout=timeout,
        transport=transport,
        cache_dir=cache_dir,
        backoff_dir=backoff_dir,
        deadline=deadline,
        backoff_key=backoff_key,
        use_etag=use_etag,
        allow_404=allow_404,
        label_timeout=label_timeout,
        label_network_error=label_network_error,
        lock_fetch=lock_fetch,
        rate_limit_fn=rate_limit_fn,
        backoff_seconds_fn=backoff_seconds_fn,
        validate_and_serialize=_validate,
    )


_T = TypeVar("_T")


def _run_parallel_bounded(
    tasks: Sequence[Callable[[], _T]],
    *,
    max_workers: int,
    deadline: float | None,
    name_prefix: str,
    on_timeout: Callable[[int], _T],
    on_error: Callable[[int, Exception], _T],
) -> list[_T]:
    """Run callables on bounded daemon threads (never ThreadPoolExecutor) respecting deadline."""
    work_q: queue.Queue[tuple[int, Callable[[], _T]]] = queue.Queue()
    for idx, fn in enumerate(tasks):
        work_q.put((idx, fn))
    lock = threading.Lock()
    slots: list[_T | None] = [None] * len(tasks)

    def _worker() -> None:
        while True:
            try:
                idx, fn = work_q.get_nowait()
            except queue.Empty:
                return
            if deadline is not None and time.monotonic() >= deadline:
                val = on_timeout(idx)
            else:
                try:
                    val = fn()
                except Exception as exc:
                    val = on_error(idx, exc)
            with lock:
                slots[idx] = val

    worker_count = max(1, min(max_workers, len(tasks)))
    threads = [
        threading.Thread(target=_worker, name=f"{name_prefix}-{i}", daemon=True)
        for i in range(worker_count)
    ]
    for t in threads:
        t.start()
    for t in threads:
        if deadline is not None:
            rem = deadline - time.monotonic()
            if rem > 0:
                t.join(timeout=rem)
        else:
            t.join()

    with lock:
        return [slot if slot is not None else on_timeout(idx) for idx, slot in enumerate(slots)]


def _resolve_openalex_api_key(explicit_key: str | None) -> str | None:
    if explicit_key is not None:
        return explicit_key.strip() or None
    env_key = os.environ.get("OPENALEX_API_KEY", "").strip()
    return env_key or None


def _fetch_github_raw_file(
    repo: str,
    file_path: str,
    *,
    token: str | None,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None,
    bucket: str,
    ttl_seconds: int,
    deadline: float | None = None,
    validate_and_serialize: Callable[[str], tuple[object, str]] | None = None,
) -> tuple[str | None, str | None, str | None]:
    """Fetch a repository text file using authenticated GitHub Contents API (default branch) when
    a token is present, or raw.githubusercontent.com/HEAD otherwise, with ETag 304 revalidation."""
    norm_path = file_path.strip().lstrip("/")
    label = f"{repo}/{norm_path}"
    quoted_path = quote(norm_path, safe="/._-~")
    if token:
        url = f"{GITHUB_API_BASE}/repos/{repo}/contents/{quoted_path}"
        headers = {**_github_headers(token), "Accept": "application/vnd.github.raw+json"}
    else:
        url = f"https://raw.githubusercontent.com/{repo}/HEAD/{quoted_path}"
        headers = {"User-Agent": "truth-mines-prior-art-checker"}
    res = _fetch_cached_text(
        url=url,
        headers=headers,
        bucket=bucket,
        cache_key=f"v2:{repo}/{norm_path}",
        ttl_seconds=ttl_seconds,
        label=label,
        timeout=timeout,
        transport=transport,
        cache_dir=cache_dir,
        deadline=deadline,
        backoff_key="github_api_raw" if token else "raw_github",
        use_etag=True,
        label_timeout=True,
        label_network_error=True,
        rate_limit_fn=_is_github_rate_limited,
        validate_and_serialize=validate_and_serialize,
    )
    if res.error is not None or res.body is None:
        return None, None, res.error or f"{label}: fetch failed"
    return res.body, res.fetched_at, None


def _validate_solved_elsewhere_payload(parsed: object) -> object:
    if not isinstance(parsed, dict) or not isinstance(parsed.get("reports"), dict):
        raise ValueError("lefttosolve/solved-elsewhere missing 'reports' object")
    return parsed


def _check_lefttosolve(
    declarations: list[str],
    all_terms: list[str],
    *,
    limit: int = DEFAULT_LIMIT,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not declarations and not all_terms:
        return VenueResult(venue="lefttosolve", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    succeeded = 0
    latest_fetched_at: str | None = None

    def fetch_json(
        url: str,
        bucket: str,
        cache_key: str,
        ttl_seconds: int,
        label: str,
        *,
        allow_404: bool = False,
        transform: Callable[[object], object] | None = None,
    ) -> tuple[dict[str, object] | None, bool]:
        nonlocal succeeded, latest_fetched_at
        res = _fetch_cached_json(
            url=url,
            headers=headers,
            bucket=bucket,
            cache_key=cache_key,
            ttl_seconds=ttl_seconds,
            label=label,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            allow_404=allow_404,
            label_timeout=True,
            label_network_error=True,
            expected_type=dict,
            transform=transform,
        )
        if res.not_found:
            succeeded += 1
            return None, False
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {label}")
            return None, res.timed_out
        latest_fetched_at = res.fetched_at or latest_fetched_at
        succeeded += 1
        return res.data, False

    solved_elsewhere_reports: dict[str, dict[str, object]] = {}
    queries_run.append("api/solved-elsewhere")
    se_data, timed_out = fetch_json(
        f"{LEFTTOSOLVE_API_BASE}/solved-elsewhere",
        "lefttosolve_solved_elsewhere",
        "solved-elsewhere",
        LEFTTOSOLVE_SOLVED_ELSEWHERE_CACHE_TTL_SECONDS,
        "lefttosolve/solved-elsewhere",
        transform=_validate_solved_elsewhere_payload,
    )
    if se_data is not None:
        raw_reports = se_data.get("reports")
        if isinstance(raw_reports, dict):
            solved_elsewhere_reports = {
                str(k): v for k, v in raw_reports.items() if isinstance(v, dict)
            }

    matched_items: dict[str, tuple[str, dict[str, object]]] = {}

    if not timed_out:
        for decl in declarations:
            quoted_decl = quote(decl, safe="._-")
            queries_run.append(f"api/problems/{decl}")
            item_data, timed_out = fetch_json(
                f"{LEFTTOSOLVE_API_BASE}/problems/{quoted_decl}",
                "lefttosolve_problems",
                f"exact:{decl}",
                LEFTTOSOLVE_PROBLEMS_CACHE_TTL_SECONDS,
                f"lefttosolve/problems/{decl}",
                allow_404=True,
            )
            if timed_out:
                break
            if isinstance(item_data, dict):
                pid = str(item_data.get("id") or decl).strip()
                if pid and pid not in matched_items:
                    matched_items[pid] = (decl, item_data)

    if not timed_out:
        for term in all_terms:
            queries_run.append(f"api/problems?q={term}")
            search_data, timed_out = fetch_json(
                f"{LEFTTOSOLVE_API_BASE}/problems?q={quote_plus(term)}",
                "lefttosolve_problems",
                f"q:{term}",
                LEFTTOSOLVE_PROBLEMS_CACHE_TTL_SECONDS,
                f"lefttosolve/problems?q={term}",
            )
            if timed_out:
                break
            if isinstance(search_data, dict):
                raw_items = search_data.get("items")
                if isinstance(raw_items, list):
                    for item in raw_items:
                        if not isinstance(item, dict):
                            continue
                        pid = str(item.get("id") or "").strip()
                        if pid and pid not in matched_items:
                            matched_items[pid] = (term, item)

    emitted_ids: set[str] = set()
    for pid, (query_term, item) in matched_items.items():
        solved = bool(item.get("solved"))
        pending = bool(item.get("pending"))
        claimed = bool(item.get("claimed"))
        live_agents = _safe_int(item.get("liveAgents"))
        se_info = solved_elsewhere_reports.get(pid)
        if not (solved or pending or claimed or live_agents > 0 or se_info is not None):
            continue
        tags: list[str] = []
        if solved:
            tags.append("solved")
        if pending:
            tags.append("pending")
        if claimed:
            tags.append("claimed")
        if live_agents > 0:
            tags.append(f"liveAgents={live_agents}")
        if se_info is not None:
            tags.append("solved-elsewhere")
        title_raw = " ".join(str(item.get("title") or pid).split())
        hit_url = f"{LEFTTOSOLVE_WEB_BASE}/problems/{quote(pid, safe='._-')}"
        summary_parts: list[str] = []
        source = str(item.get("source") or "").strip()
        if source:
            summary_parts.append(f"source={source}")
        se_url = str(se_info.get("url") or "").strip() if se_info else ""
        if se_url:
            summary_parts.append(f"external={se_url}")
        excerpt = " ".join(str(item.get("excerpt") or "").split())[:140]
        if excerpt:
            summary_parts.append(excerpt)
        hit_date = str(se_info.get("at") or "")[:10] or None if se_info else None
        emitted_ids.add(pid)
        if hit_url not in hits_by_url:
            hits_by_url[hit_url] = PriorArtHit(
                venue="lefttosolve",
                query=query_term,
                title=f"[{', '.join(tags)}] {title_raw}",
                url=hit_url,
                date=hit_date,
                summary=" · ".join(summary_parts)[:220],
            )

    se_direct_added = 0
    for pid, info in solved_elsewhere_reports.items():
        if pid in emitted_ids:
            continue
        rep_url = str(info.get("url") or "").strip()
        haystack = f"{pid}\n{rep_url}"
        matched_term = next((t for t in all_terms if _matches_override_term(t, haystack)), None)
        if not matched_term:
            continue
        hit_url = rep_url or f"{LEFTTOSOLVE_WEB_BASE}/problems/{quote(pid, safe='._-')}"
        if hit_url in hits_by_url:
            continue
        if limit > 0 and se_direct_added >= limit * max(1, len(all_terms)):
            break
        se_direct_added += 1
        hits_by_url[hit_url] = PriorArtHit(
            venue="lefttosolve",
            query=matched_term,
            title=f"[solved-elsewhere] {pid}",
            url=hit_url,
            date=str(info.get("at") or "")[:10] or None,
            summary=f"lefttosolve id={pid}",
        )

    hits = tuple(hits_by_url.values())
    if errors:
        status = "partial" if succeeded > 0 else "error"
        return VenueResult(
            venue="lefttosolve",
            status=status,
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
            fetched_at=latest_fetched_at,
        )
    return VenueResult(
        venue="lefttosolve",
        status="ok",
        queries_run=tuple(queries_run),
        hits=hits,
        fetched_at=latest_fetched_at,
    )


_ERDOS_NUM_RE = re.compile(
    r"(?:\berd[oőö]s\s*(?:problem\s*|conjecture\s*)?#?\s*(\d{1,4})\b|\bErdos(\d{1,4})\b)",
    re.IGNORECASE,
)
_OEIS_ID_RE = re.compile(r"(?:\b|Oeis)(A\d{6})\b")
_ERDOS_OPEN_STATES = frozenset({"open", "falsifiable", "verifiable", "decidable"})


def _extract_erdos_and_oeis_ids(terms: Sequence[str]) -> tuple[set[str], set[str]]:
    erdos_nums: set[str] = set()
    oeis_ids: set[str] = set()
    for term in terms:
        for match in _ERDOS_NUM_RE.finditer(term):
            raw = match.group(1) or match.group(2)
            if raw:
                erdos_nums.add(str(int(raw)))
        for match in _OEIS_ID_RE.finditer(term):
            oeis_ids.add(match.group(1).upper())
    return erdos_nums, oeis_ids


def _unquote_yaml_scalar(value: str) -> str:
    s = value.strip()
    if len(s) >= 2 and s[0] == s[-1] and s[0] in ('"', "'"):
        inner = s[1:-1]
        if s[0] == '"':
            inner = inner.replace('\\"', '"').replace("\\\\", "\\")
        return inner.strip()
    return s


def _parse_yaml_inline_list(value: str) -> list[str]:
    s = value.strip()
    if not (s.startswith("[") and s.endswith("]")):
        return []
    inner = s[1:-1].strip()
    if not inner:
        return []
    return [_unquote_yaml_scalar(part) for part in inner.split(",") if _unquote_yaml_scalar(part)]


def _parse_erdosproblems_yaml(text: str) -> list[dict[str, object]]:
    """Minimal stdlib parser for teorth/erdosproblems data/problems.yaml."""
    entries: list[dict[str, object]] = []
    current: dict[str, object] | None = None
    section: str | None = None
    last_nested_key: str | None = None

    def flush() -> None:
        nonlocal current
        if current is not None and current.get("number"):
            entries.append(current)
        current = None

    for raw_line in text.splitlines():
        if not raw_line.strip() or raw_line.lstrip().startswith("#"):
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" "))
        stripped = raw_line.strip()

        if indent == 0 and stripped.startswith("- "):
            flush()
            current = {"oeis": []}
            section = None
            last_nested_key = None
            rest = stripped[2:].strip()
            if ":" in rest:
                k, v = rest.split(":", 1)
                current[k.strip()] = _unquote_yaml_scalar(v)
            continue

        if current is None:
            continue

        if indent == 2 and ":" in stripped and not stripped.startswith("- "):
            k, v = stripped.split(":", 1)
            key = k.strip()
            val = v.strip()
            last_nested_key = None
            if not val:
                section = key
                if key == "oeis":
                    current.setdefault("oeis", [])
                else:
                    current.setdefault(key, {})
            else:
                section = None
                if key == "oeis":
                    current["oeis"] = _parse_yaml_inline_list(val)
                else:
                    current[key] = _unquote_yaml_scalar(val)
            continue

        if indent == 4 and section is not None:
            if section == "oeis" and stripped.startswith("- "):
                oeis_list = current.setdefault("oeis", [])
                if isinstance(oeis_list, list):
                    oeis_list.append(_unquote_yaml_scalar(stripped[2:]))
                continue
            if stripped.startswith("- "):
                continue
            if ":" in stripped:
                k, v = stripped.split(":", 1)
                sub_key = k.strip()
                sub_val = _unquote_yaml_scalar(v)
                sub_dict = current.setdefault(section, {})
                if isinstance(sub_dict, dict):
                    sub_dict[sub_key] = sub_val
                    last_nested_key = sub_key
            continue

        if indent >= 6 and section is not None and last_nested_key is not None:
            sub_dict = current.get(section)
            if isinstance(sub_dict, dict) and isinstance(sub_dict.get(last_nested_key), str):
                cont = stripped.rstrip('"') if stripped.endswith('"') else stripped
                prev = sub_dict[last_nested_key].lstrip('"')
                sub_dict[last_nested_key] = f"{prev} {cont}".strip()

    flush()
    return entries


def _check_erdosproblems(
    all_terms: list[str],
    *,
    token: str | None = None,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not all_terms:
        return VenueResult(venue="erdosproblems", status="skipped", queries_run=(), hits=())
    erdos_nums, oeis_ids = _extract_erdos_and_oeis_ids(all_terms)
    if not erdos_nums and not oeis_ids:
        return VenueResult(
            venue="erdosproblems",
            status="not_applicable",
            queries_run=(),
            hits=(),
            coverage="no Erdős/OEIS identifiers",
        )

    queries_run = tuple(
        [f"erdos#{n}" for n in sorted(erdos_nums, key=int)]
        + [f"oeis:{a}" for a in sorted(oeis_ids)]
    )
    def _validate_erdos_yaml(raw_body: str) -> tuple[object, str]:
        parsed = _parse_erdosproblems_yaml(raw_body)
        if not parsed:
            raise ValueError("teorth/erdosproblems data/problems.yaml parsed 0 entries")
        return parsed, raw_body

    body, fetched_at, err = _fetch_github_raw_file(
        ERDOSPROBLEMS_REPO,
        ERDOSPROBLEMS_PATH,
        token=token,
        timeout=timeout,
        transport=transport,
        cache_dir=cache_dir,
        bucket="erdosproblems",
        ttl_seconds=ERDOSPROBLEMS_CACHE_TTL_SECONDS,
        deadline=deadline,
        validate_and_serialize=_validate_erdos_yaml,
    )
    if err is not None or body is None:
        return VenueResult(
            venue="erdosproblems",
            status="error",
            queries_run=queries_run,
            hits=(),
            error=err or "failed to fetch teorth/erdosproblems data/problems.yaml",
            fetched_at=fetched_at,
        )

    entries = _parse_erdosproblems_yaml(body)
    hits_by_key: dict[str, PriorArtHit] = {}
    for entry in entries:
        num = str(entry.get("number") or "").strip()
        if not num:
            continue
        entry_oeis = {str(a).upper() for a in (entry.get("oeis") or []) if isinstance(a, str)}
        matched_by: list[str] = []
        if num in erdos_nums:
            matched_by.append(f"erdos#{num}")
        matched_oeis = sorted(entry_oeis & oeis_ids)
        for oeis in matched_oeis:
            matched_by.append(f"oeis:{oeis}")
        if not matched_by:
            continue

        status_dict = entry.get("status") if isinstance(entry.get("status"), dict) else {}
        informal_dict = entry.get("informal_status") if isinstance(entry.get("informal_status"), dict) else {}
        formal_dict = entry.get("formal_status") if isinstance(entry.get("formal_status"), dict) else {}
        forum_dict = entry.get("forum") if isinstance(entry.get("forum"), dict) else {}

        status_state = str(status_dict.get("state") or "").strip()
        informal_state = str(informal_dict.get("state") or "").strip()
        formal_state = str(formal_dict.get("state") or "").strip()
        formal_url = str(formal_dict.get("url") or "").strip()
        formal_note = " ".join(str(formal_dict.get("note") or "").split())
        try:
            proof_claims = int(str(forum_dict.get("proof_claims") or "0").strip())
        except ValueError:
            proof_claims = 0

        non_open = (
            (bool(status_state) and status_state.lower() not in _ERDOS_OPEN_STATES)
            or (bool(informal_state) and informal_state.lower() not in _ERDOS_OPEN_STATES)
            or (bool(formal_state) and formal_state.lower() not in ("unformalized", "no", "none"))
            or proof_claims > 0
        )
        if not non_open:
            continue

        page_url = f"{ERDOSPROBLEMS_WEB_BASE}/{num}"
        hit_url = formal_url or page_url
        hit_date = (
            str(formal_dict.get("last_update") or status_dict.get("last_update") or informal_dict.get("last_update") or "")[:10]
            or None
        )
        label_state = status_state or formal_state or f"proof_claims={proof_claims}"
        summary_parts: list[str] = []
        if status_state:
            summary_parts.append(f"status={status_state}")
        if formal_state and formal_state.lower() != "unformalized":
            summary_parts.append(f"formal={formal_state}")
        if proof_claims > 0:
            summary_parts.append(f"proof_claims={proof_claims}")
        if formal_url:
            summary_parts.append(page_url)
        if formal_note:
            summary_parts.append(formal_note[:140])
        hits_by_key[num] = PriorArtHit(
            venue="erdosproblems",
            query=matched_by[0],
            title=f"Erdős #{num} [{label_state}]",
            url=hit_url,
            date=hit_date,
            summary=" · ".join(summary_parts)[:240],
        )

    return VenueResult(
        venue="erdosproblems",
        status="ok",
        queries_run=queries_run,
        hits=tuple(hits_by_key.values()),
        coverage=f"{len(entries)} entries",
        fetched_at=fetched_at,
    )


def _parse_arxiv_atom(body: str, search_q: str, limit: int) -> list[PriorArtHit]:
    root = ET.fromstring(body)
    hits: list[PriorArtHit] = []
    seen_urls: set[str] = set()
    for entry in root.findall("atom:entry", ATOM_NS)[:limit]:
        entry_url = (entry.findtext("atom:id", default="", namespaces=ATOM_NS) or "").strip()
        if not entry_url or entry_url in seen_urls:
            continue
        seen_urls.add(entry_url)
        title = " ".join((entry.findtext("atom:title", default="", namespaces=ATOM_NS) or "").split())
        published = (entry.findtext("atom:published", default="", namespaces=ATOM_NS) or "")[:10] or None
        authors = [
            (a.findtext("atom:name", default="", namespaces=ATOM_NS) or "").strip()
            for a in entry.findall("atom:author", ATOM_NS)
        ]
        summary = ", ".join(a for a in authors[:3] if a)
        hits.append(
            PriorArtHit(
                venue="arxiv",
                query=search_q,
                title=title,
                url=entry_url,
                date=published,
                summary=summary,
            )
        )
    return hits


def _datacite_query(term: str) -> str:
    escaped = term.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}" OR identifiers.identifier:"{escaped}"'


def _datacite_hit_date(attrs: dict[str, object]) -> str | None:
    dates = attrs.get("dates")
    if isinstance(dates, list):
        for entry in dates:
            if isinstance(entry, dict) and entry.get("dateType") == "Submitted":
                raw = str(entry.get("date") or "").strip()
                if re.match(r"^\d{4}-\d{2}-\d{2}", raw):
                    return raw[:10]
    for key in ("registered", "created", "published"):
        raw = str(attrs.get(key) or "").strip()
        if raw:
            return raw[:10]
    pub_year = attrs.get("publicationYear")
    if pub_year is not None and str(pub_year).strip():
        return str(pub_year).strip()
    return None


def _format_datacite_creator(creator: object) -> str:
    if not isinstance(creator, dict):
        return ""
    given = str(creator.get("givenName") or "").strip()
    family = str(creator.get("familyName") or "").strip()
    if given and family:
        return f"{given} {family}"
    return str(creator.get("name") or "").strip()


def _references_excluded_repo(text: str, excluded_repos: set[str]) -> bool:
    if not text or not excluded_repos:
        return False
    for match in GITHUB_REPO_URL_RE.finditer(text):
        owner = match.group(1).lower()
        repo = match.group(2).rstrip(".,;:)").lower()
        if repo.endswith(".git"):
            repo = repo[:-4]
        if f"{owner}/{repo}" in excluded_repos:
            return True
    return False


def _normalize_doi(value: str) -> str:
    cleaned = value.strip().lower()
    for prefix in ("https://doi.org/", "http://doi.org/", "https://dx.doi.org/", "http://dx.doi.org/", "doi:"):
        if cleaned.startswith(prefix):
            return cleaned[len(prefix):].strip()
    return cleaned


def _datacite_concept_key(attrs: dict[str, object], raw_id: str) -> str:
    related = attrs.get("relatedIdentifiers")
    if isinstance(related, list):
        for entry in related:
            if not isinstance(entry, dict):
                continue
            rel_type = str(entry.get("relationType") or "").strip().lower()
            if rel_type == "isversionof":
                rel_id = str(entry.get("relatedIdentifier") or entry.get("identifier") or "").strip()
                if rel_id:
                    return _normalize_doi(rel_id)
    return _normalize_doi(raw_id)


def _is_excluded_datacite_attrs(attrs: dict[str, object], excluded_repos: set[str]) -> bool:
    attr_url = attrs.get("url")
    if isinstance(attr_url, str) and _references_excluded_repo(attr_url, excluded_repos):
        return True
    related = attrs.get("relatedIdentifiers")
    if isinstance(related, list):
        for entry in related:
            if isinstance(entry, dict):
                candidate = str(entry.get("relatedIdentifier") or entry.get("identifier") or "")
            elif isinstance(entry, str):
                candidate = entry
            else:
                continue
            if _references_excluded_repo(candidate, excluded_repos):
                return True
    return False


def _parse_datacite_hits(
    body: str,
    search_q: str,
    limit: int,
    *,
    venue: str,
    doi_prefix: str,
    excluded_repos: set[str] | None = None,
) -> list[PriorArtHit]:
    data = json.loads(body)
    if not isinstance(data, dict):
        raise ValueError("DataCite response must be a JSON object")
    items = data.get("data")
    if not isinstance(items, list) or limit <= 0:
        return []
    norm_excluded = {r.strip().lower() for r in (excluded_repos or set()) if r.strip()}
    arxiv_doi_prefix = f"{doi_prefix.lower()}/arxiv."
    hits: list[PriorArtHit] = []
    seen_urls: set[str] = set()
    seen_concepts: set[str] = set()
    for item in items:
        if len(hits) >= limit:
            break
        if not isinstance(item, dict):
            continue
        attrs = item.get("attributes")
        if not isinstance(attrs, dict):
            attrs = {}
        if norm_excluded and _is_excluded_datacite_attrs(attrs, norm_excluded):
            continue
        raw_id = str(item.get("id") or attrs.get("doi") or "").strip()
        concept_key = ""
        if venue == "zenodo":
            concept_key = _datacite_concept_key(attrs, raw_id)
            if concept_key and concept_key in seen_concepts:
                continue
            if raw_id:
                entry_url = raw_id if raw_id.startswith(("http://", "https://")) else f"https://doi.org/{raw_id}"
            else:
                entry_url = str(attrs.get("url") or "").strip()
        elif venue == "arxiv" and raw_id.lower().startswith(arxiv_doi_prefix) and len(raw_id) > len(arxiv_doi_prefix):
            entry_url = f"https://arxiv.org/abs/{raw_id[len(arxiv_doi_prefix):]}"
        else:
            attr_url = str(attrs.get("url") or "").strip()
            entry_url = attr_url or (f"https://doi.org/{raw_id}" if raw_id else "")
        if not entry_url or entry_url in seen_urls:
            continue
        seen_urls.add(entry_url)
        if concept_key:
            seen_concepts.add(concept_key)
        title = ""
        raw_titles = attrs.get("titles")
        if isinstance(raw_titles, list):
            for entry in raw_titles:
                if isinstance(entry, dict):
                    candidate = " ".join(str(entry.get("title") or "").split())
                    if candidate:
                        title = candidate
                        break
        if not title:
            title = raw_id or entry_url
        raw_creators = attrs.get("creators")
        authors = (
            [name for c in raw_creators if (name := _format_datacite_creator(c))][:3]
            if isinstance(raw_creators, list)
            else []
        )
        hits.append(
            PriorArtHit(
                venue=venue,
                query=search_q,
                title=title,
                url=entry_url,
                date=_datacite_hit_date(attrs),
                summary=", ".join(authors),
            )
        )
    return hits


def _read_cached_hits(
    cache_dir: Path | None,
    bucket: str,
    venue: str,
    ttl_seconds: int,
    cache_key: str,
    search_q: str,
) -> list[PriorArtHit] | None:
    raw = _cache_read(cache_dir, bucket, cache_key, ttl_seconds)
    if raw is None:
        return None
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError:
        return None
    if not isinstance(payload, dict) or not isinstance(payload.get("hits"), list):
        return None
    hits: list[PriorArtHit] = []
    for item in payload["hits"]:
        if not isinstance(item, dict):
            return None
        url = str(item.get("url") or "").strip()
        if not url:
            continue
        date_val = item.get("date")
        hits.append(
            PriorArtHit(
                venue=venue,
                query=search_q,
                title=str(item.get("title") or "").strip(),
                url=url,
                date=str(date_val) if date_val else None,
                summary=str(item.get("summary") or ""),
            )
        )
    return hits


def _write_cached_hits(
    cache_dir: Path | None,
    bucket: str,
    cache_key: str,
    source: str,
    hits: list[PriorArtHit],
) -> None:
    if cache_dir is None:
        return
    payload = {
        "source": source,
        "hits": [
            {"title": h.title, "url": h.url, "date": h.date, "summary": h.summary}
            for h in hits
        ],
    }
    _cache_write(cache_dir, bucket, cache_key, json.dumps(payload, ensure_ascii=False))


_ARXIV_STRIP_CHARS_RE = re.compile(r'["()\[\]*~]')


def _format_arxiv_query(term: str) -> str:
    cleaned = " ".join(_ARXIV_STRIP_CHARS_RE.sub(" ", term).split()).strip()
    if not cleaned:
        return ""
    tokens = cleaned.split()
    if len(tokens) == 1:
        return f'all:"{tokens[0]}"'
    return " AND ".join(f'all:"{tok}"' for tok in tokens)


def _check_arxiv(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    backoff_dir: Path | None | object = _UNSET_BACKOFF_DIR,
    delay_seconds: float = ARXIV_REQUEST_DELAY_SECONDS,
    sleep: Callable[[float], None] = time.sleep,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="arxiv", status="skipped", queries_run=(), hits=())
    effective_backoff_dir: Path | None = cache_dir if backoff_dir is _UNSET_BACKOFF_DIR else backoff_dir  # type: ignore[assignment]
    arxiv_headers = {"User-Agent": "truth-mines-prior-art-checker"}
    datacite_headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0
    made_arxiv_request = False
    use_process_backoff = transport is default_transport
    arxiv_blocked = use_process_backoff and _is_process_backed_off("arxiv", effective_backoff_dir)

    for term in terms:
        search_q = _format_arxiv_query(term)
        if not search_q:
            continue
        queries_run.append(search_q)
        cache_key = f"v2:{limit}:{search_q.lower()}"

        term_hits = _read_cached_hits(
            cache_dir, "arxiv", "arxiv", ARXIV_CACHE_TTL_SECONDS, cache_key, search_q
        )
        if term_hits is None:
            arxiv_block_status: int | None = None
            if not arxiv_blocked and use_process_backoff and _is_process_backed_off("arxiv", effective_backoff_dir):
                arxiv_blocked = True
            if not arxiv_blocked:
                req_timeout = _effective_timeout(timeout, deadline)
                if req_timeout is None:
                    timed_out = True
                    errors.append("wall-clock timeout exceeded")
                    break
                if made_arxiv_request and delay_seconds > 0:
                    sleep(delay_seconds)
                    req_timeout = _effective_timeout(timeout, deadline)
                    if req_timeout is None:
                        timed_out = True
                        errors.append("wall-clock timeout exceeded")
                        break
                made_arxiv_request = True
                url = (
                    f"{ARXIV_API_URL}?search_query={quote_plus(search_q)}"
                    f"&max_results={limit}&sortBy=submittedDate&sortOrder=descending"
                )
                try:
                    resp = transport("GET", url, arxiv_headers, req_timeout)
                except RuntimeError as exc:
                    errors.append(str(exc))
                    continue
                if resp.status == 200:
                    try:
                        term_hits = _parse_arxiv_atom(resp.body, search_q, limit)
                    except ET.ParseError as exc:
                        errors.append(f"XML parse error for {search_q}: {exc}")
                        continue
                    _write_cached_hits(cache_dir, "arxiv", cache_key, "arxiv", term_hits)
                elif resp.status in (403, 429):
                    arxiv_blocked = True
                    arxiv_block_status = resp.status
                    if use_process_backoff:
                        _set_process_backoff(
                            "arxiv", _parse_retry_after(resp.headers), cache_dir=effective_backoff_dir
                        )
                else:
                    errors.append(_format_http_error(resp.status, search_q))
                    continue

            if term_hits is None:
                req_timeout = _effective_timeout(timeout, deadline)
                if req_timeout is None:
                    timed_out = True
                    errors.append("wall-clock timeout exceeded")
                    break
                dc_query = _datacite_query(term)
                dc_url = (
                    f"{DATACITE_API_URL}?prefix={ARXIV_DOI_PREFIX}"
                    f"&query={quote_plus(dc_query)}&page%5Bsize%5D={limit}&sort=-created"
                )
                error_prefix = f"arXiv HTTP {arxiv_block_status}; " if arxiv_block_status is not None else ""
                try:
                    dc_resp = transport("GET", dc_url, datacite_headers, req_timeout)
                except RuntimeError as exc:
                    errors.append(f"{error_prefix}DataCite fallback: {exc}")
                    continue
                if dc_resp.status != 200:
                    errors.append(f"{error_prefix}DataCite fallback {_format_http_error(dc_resp.status, search_q)}")
                    continue
                try:
                    term_hits = _parse_datacite_hits(
                        dc_resp.body,
                        search_q,
                        limit,
                        venue="arxiv",
                        doi_prefix=ARXIV_DOI_PREFIX,
                    )
                except (json.JSONDecodeError, ValueError) as exc:
                    errors.append(f"{error_prefix}DataCite JSON parse error for {search_q}: {exc}")
                    continue
                _write_cached_hits(cache_dir, "arxiv", cache_key, "datacite", term_hits)

        succeeded += 1
        for hit in term_hits:
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
        return VenueResult(
            venue="arxiv",
            status=status,
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="arxiv", status="ok", queries_run=tuple(queries_run), hits=hits)


_OPENALEX_BARE_NUM_RE = re.compile(r"^[+-]?\d+(?:[.,_]\d+)*(?:[eE][+-]?\d+)?$")
_OPENALEX_ARXIV_ID_RE = re.compile(
    r"^(?:arXiv:)?(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?$",
    re.IGNORECASE,
)
_OPENALEX_DOI_TERM_RE = re.compile(
    r"^(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?(10\.\d{4,9}/\S+)$",
    re.IGNORECASE,
)
_OPENALEX_NON_SEARCH_ID_RE = re.compile(
    r"^(?:(?:QIQCOP|QEC)-\d+|ARR-20\d{2}-[A-Z0-9]{8,})$",
    re.IGNORECASE,
)
_OPENALEX_STRIP_CHARS_RE = re.compile(r'["*~()\[\]{}]')
_OPENALEX_BOOL_WORD_RE = re.compile(r"\b(AND|OR|NOT)\b")
_OPENALEX_WORK_ID_RE = re.compile(r"\b(W\d+)\b", re.IGNORECASE)
_OPENALEX_SELECT_FIELDS = "id,doi,display_name,publication_date,authorships,primary_location"


def _format_openalex_search_query(term: str) -> str:
    cleaned = " ".join(_OPENALEX_STRIP_CHARS_RE.sub(" ", term).split()).strip()
    if not cleaned:
        return ""
    return _OPENALEX_BOOL_WORD_RE.sub(lambda m: m.group(1).lower(), cleaned)


def _classify_openalex_term(term: str) -> tuple[str, str] | None:
    s = term.strip()
    if not s:
        return None
    m_doi = _OPENALEX_DOI_TERM_RE.fullmatch(s)
    if m_doi:
        doi = m_doi.group(1).rstrip(".,;:)")
        if doi:
            return ("doi", doi)
    if _OPENALEX_BARE_NUM_RE.fullmatch(s):
        return None
    if _OPENALEX_ARXIV_ID_RE.fullmatch(s):
        return None
    if _OPENALEX_NON_SEARCH_ID_RE.fullmatch(s):
        return None
    formatted = _format_openalex_search_query(s)
    if not formatted:
        return None
    return ("search", formatted)


def _sanitize_openalex_payload(parsed: object, *, label: str) -> object:
    if not isinstance(parsed, dict):
        raise ValueError(f"JSON parse error for {label}: expected dict")
    meta = parsed.get("meta")
    if isinstance(meta, dict):
        if meta.get("timed_out") is True:
            raise ValueError(f"OpenAlex search timed out for {label}")
        if "notice" in meta:
            cleaned = dict(parsed)
            cleaned_meta = dict(meta)
            cleaned_meta.pop("notice", None)
            cleaned["meta"] = cleaned_meta
            return cleaned
    return parsed


def _record_openalex_telemetry(
    telemetry_dir: Path | None,
    *,
    kind: str,
    auth: str,
    query: str,
    res: _CachedFetchResult,
) -> None:
    if telemetry_dir is None:
        return
    hdrs = res.response_headers or {}
    meta_count: int | None = None
    if isinstance(res.data, dict):
        meta = res.data.get("meta")
        if isinstance(meta, dict) and isinstance(meta.get("count"), int):
            meta_count = meta["count"]
    record: dict[str, object] = {
        "ts": _utc_now_iso(),
        "pid": os.getpid(),
        "kind": kind,
        "auth": auth,
        "cached": res.from_cache,
        "query_hash": hashlib.sha256(query.lower().encode("utf-8")).hexdigest()[:16],
        "status": res.http_status,
        "cost_usd": hdrs.get("x-ratelimit-cost-usd"),
        "remaining_usd": hdrs.get("x-ratelimit-remaining-usd"),
        "prepaid_remaining_usd": hdrs.get("x-ratelimit-prepaid-remaining-usd"),
        "limit_usd": hdrs.get("x-ratelimit-limit-usd"),
        "reset_seconds": hdrs.get("x-ratelimit-reset"),
        "meta_count": meta_count,
        "rate_limited": res.rate_limited,
        "reason": res.rate_limit_reason,
    }
    line = (json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    log_path = telemetry_dir / "openalex-usage.jsonl"
    try:
        telemetry_dir.mkdir(parents=True, exist_ok=True)
        fd = os.open(log_path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        try:
            os.write(fd, line)
        finally:
            os.close(fd)
    except OSError:
        pass


def _extract_openalex_work_hit(work: dict[str, object], query_label: str) -> PriorArtHit | None:
    primary = work.get("primary_location") or {}
    if not isinstance(primary, dict):
        primary = {}
    work_url = str(work.get("doi") or primary.get("landing_page_url") or work.get("id") or "").strip()
    if not work_url:
        return None
    title = " ".join(str(work.get("display_name") or work.get("id") or "").split())
    published = str(work.get("publication_date") or "")[:10] or None
    authors = [
        str((a.get("author") or {}).get("display_name") or "").strip()
        for a in (work.get("authorships") or [])[:3]
        if isinstance(a, dict)
    ]
    source_obj = primary.get("source")
    venue_name = str(source_obj.get("display_name") or "").strip() if isinstance(source_obj, dict) else ""
    parts = [", ".join(a for a in authors if a)]
    if venue_name:
        parts.append(venue_name)
    summary = " · ".join(p for p in parts if p)
    return PriorArtHit(
        venue="openalex",
        query=query_label,
        title=title,
        url=work_url,
        date=published,
        summary=summary,
    )


def _openalex_backoff_seconds(resp: HttpResponse) -> tuple[float, float, str | None]:
    exhausted, reason = _is_openalex_budget_exhausted(resp.headers, resp.body)
    if exhausted:
        seconds = _parse_retry_after(
            resp.headers,
            default_seconds=_OPENALEX_MAX_BACKOFF_SECONDS,
            max_backoff_seconds=_OPENALEX_MAX_BACKOFF_SECONDS,
            response_body=resp.body,
        )
        return seconds, _OPENALEX_MAX_BACKOFF_SECONDS, reason or "daily_budget"
    seconds = _parse_retry_after(
        resp.headers,
        default_seconds=30.0,
        max_backoff_seconds=_MAX_BACKOFF_SECONDS,
        response_body=resp.body,
    )
    return seconds, _MAX_BACKOFF_SECONDS, reason or "rate_limit"


def _check_openalex(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    api_key: str | None = None,
    cache_dir: Path | None = None,
    backoff_dir: Path | None | object = _UNSET_BACKOFF_DIR,
    deadline: float | None = None,
    max_search_terms: int | None = None,
    max_doi_terms: int | None = None,
    fetch_citing: bool = True,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="openalex", status="skipped", queries_run=(), hits=())

    effective_backoff_dir: Path | None = cache_dir if backoff_dir is _UNSET_BACKOFF_DIR else backoff_dir  # type: ignore[assignment]
    telemetry_dir = effective_backoff_dir or cache_dir
    classified: list[tuple[str, str]] = []
    seen_classified: set[tuple[str, str]] = set()
    search_count = 0
    doi_count = 0
    for term in terms:
        item = _classify_openalex_term(term)
        if item is None:
            continue
        kind, value = item
        dedupe_key = (kind, value.lower())
        if dedupe_key in seen_classified:
            continue
        if kind == "search" and max_search_terms is not None and search_count >= max_search_terms:
            continue
        if kind == "doi" and max_doi_terms is not None and doi_count >= max_doi_terms:
            continue
        seen_classified.add(dedupe_key)
        classified.append((kind, value))
        if kind == "search":
            search_count += 1
        elif kind == "doi":
            doi_count += 1

    if not classified:
        return VenueResult(venue="openalex", status="not_applicable", queries_run=(), hits=())

    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"
    auth_mode = "keyed" if api_key else "anon"
    backoff_key = f"openalex:{auth_mode}"
    fetch_per_page = min(100, max(OPENALEX_FETCH_PER_PAGE, limit))

    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0

    for kind, value in classified:
        if kind == "doi":
            query_label = f"doi:{value}"
            queries_run.append(query_label)
            url = f"{OPENALEX_API_URL}/https://doi.org/{quote(value, safe='/')}?select={_OPENALEX_SELECT_FIELDS}"
            res = _fetch_cached_json(
                url=url,
                headers=headers,
                bucket="openalex",
                cache_key=f"v2:doi:{value.lower()}",
                ttl_seconds=OPENALEX_CACHE_TTL_SECONDS,
                label=query_label,
                timeout=timeout,
                transport=transport,
                cache_dir=cache_dir,
                backoff_dir=effective_backoff_dir,
                deadline=deadline,
                backoff_key=backoff_key,
                allow_404=True,
                lock_fetch=True,
                backoff_seconds_fn=_openalex_backoff_seconds,
                expected_type=dict,
                transform=lambda p, lbl=query_label: _sanitize_openalex_payload(p, label=lbl),
            )
            _record_openalex_telemetry(telemetry_dir, kind="doi", auth=auth_mode, query=value, res=res)
            if res.not_found:
                succeeded += 1
                continue
            if res.error is not None or not isinstance(res.data, dict):
                errors.append(res.error or f"failed to fetch {query_label}")
                if res.timed_out:
                    timed_out = True
                    break
                if res.rate_limited:
                    break
                continue
            work = res.data
            succeeded += 1
            hit = _extract_openalex_work_hit(work, query_label)
            if hit is not None and hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

            if fetch_citing:
                raw_id = str(work.get("id") or "")
                m_wid = _OPENALEX_WORK_ID_RE.search(raw_id)
                if m_wid:
                    work_id = m_wid.group(1).upper()
                    cites_label = f"cites:{work_id}"
                    queries_run.append(cites_label)
                    cites_url = (
                        f"{OPENALEX_API_URL}?filter=cites:{work_id}"
                        f"&sort=publication_date:desc&per-page={fetch_per_page}"
                        f"&select={_OPENALEX_SELECT_FIELDS}"
                    )
                    cites_cache_key = (
                        f"v2:cites:{work_id}"
                        if fetch_per_page == OPENALEX_FETCH_PER_PAGE
                        else f"v2:cites:{work_id}:p{fetch_per_page}"
                    )
                    cites_res = _fetch_cached_json(
                        url=cites_url,
                        headers=headers,
                        bucket="openalex",
                        cache_key=cites_cache_key,
                        ttl_seconds=OPENALEX_CACHE_TTL_SECONDS,
                        label=cites_label,
                        timeout=timeout,
                        transport=transport,
                        cache_dir=cache_dir,
                        backoff_dir=effective_backoff_dir,
                        deadline=deadline,
                        backoff_key=backoff_key,
                        lock_fetch=True,
                        backoff_seconds_fn=_openalex_backoff_seconds,
                        expected_type=dict,
                        transform=lambda p, lbl=cites_label: _sanitize_openalex_payload(p, label=lbl),
                    )
                    _record_openalex_telemetry(
                        telemetry_dir, kind="cites", auth=auth_mode, query=work_id, res=cites_res
                    )
                    if cites_res.error is not None or not isinstance(cites_res.data, dict):
                        errors.append(cites_res.error or f"failed to fetch {cites_label}")
                        if cites_res.timed_out:
                            timed_out = True
                            break
                        if cites_res.rate_limited:
                            break
                        continue
                    raw_cites = cites_res.data.get("results")
                    citing_works = raw_cites if isinstance(raw_cites, list) else []
                    for cwork in citing_works[:limit]:
                        if not isinstance(cwork, dict):
                            continue
                        chit = _extract_openalex_work_hit(cwork, cites_label)
                        if chit is not None and chit.url not in hits_by_url:
                            hits_by_url[chit.url] = chit
            continue

        search_q = value
        queries_run.append(search_q)
        url = (
            f"{OPENALEX_API_URL}?search={quote_plus(search_q)}&per-page={fetch_per_page}"
            f"&select={_OPENALEX_SELECT_FIELDS}"
        )
        cache_key = (
            f"v2:search:{search_q.lower()}"
            if fetch_per_page == OPENALEX_FETCH_PER_PAGE
            else f"v2:search:{search_q.lower()}:p{fetch_per_page}"
        )
        res = _fetch_cached_json(
            url=url,
            headers=headers,
            bucket="openalex",
            cache_key=cache_key,
            ttl_seconds=OPENALEX_CACHE_TTL_SECONDS,
            label=search_q,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            backoff_dir=effective_backoff_dir,
            deadline=deadline,
            backoff_key=backoff_key,
            lock_fetch=True,
            backoff_seconds_fn=_openalex_backoff_seconds,
            expected_type=dict,
            transform=lambda p, lbl=search_q: _sanitize_openalex_payload(p, label=lbl),
        )
        _record_openalex_telemetry(telemetry_dir, kind="search", auth=auth_mode, query=search_q, res=res)
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {search_q}")
            if res.timed_out:
                timed_out = True
                break
            if res.rate_limited:
                break
            continue

        data = res.data
        succeeded += 1
        raw_results = data.get("results")
        works = raw_results if isinstance(raw_results, list) else []
        for work in works[:limit]:
            if not isinstance(work, dict):
                continue
            hit = _extract_openalex_work_hit(work, search_q)
            if hit is not None and hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue="openalex",
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
    )


def _clean_hexagon_term(term: str) -> str:
    cleaned = term.replace('"', "").strip()
    if not cleaned:
        return ""
    return cleaned.encode("utf-8")[:HEXAGON_SEARCH_MAX_BYTES].decode("utf-8", errors="ignore").rstrip()


def _check_hexagon(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="hexagon", status="skipped", queries_run=(), hits=())
    search_terms = _dedupe_preserve([_clean_hexagon_term(t) for t in terms])
    if not search_terms:
        return VenueResult(venue="hexagon", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0

    for search_term in search_terms:
        queries_run.append(search_term)
        res = _fetch_cached_json(
            url=f"{HEXAGON_API_URL}?q={quote_plus(search_term)}&limit={limit}",
            headers=headers,
            bucket="hexagon",
            cache_key=f"{limit}:{search_term}",
            ttl_seconds=HEXAGON_CACHE_TTL_SECONDS,
            label=search_term,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            expected_type=dict,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {search_term}")
            if res.timed_out:
                timed_out = True
                break
            continue

        data = res.data
        succeeded += 1
        raw_works = data.get("works")
        works = raw_works if isinstance(raw_works, list) else []
        for work in works[:limit]:
            if not isinstance(work, dict):
                continue
            identifier = str(work.get("identifier") or work.get("id") or "").strip()
            links = work.get("links")
            record_url = str(links.get("record") or "").strip() if isinstance(links, dict) else ""
            work_url = record_url or (f"https://hexagonmath.org/abs/{identifier}" if identifier else "")
            if not work_url or work_url in hits_by_url:
                continue
            raw_title = " ".join(str(work.get("title") or "").split())
            title = raw_title or identifier or work_url
            raw_date = str(work.get("publishedAt") or work.get("createdAt") or "").strip()
            published = raw_date[:10] or None
            raw_authors = work.get("authors")
            authors: list[str] = []
            if isinstance(raw_authors, list):
                for author in raw_authors:
                    name = str(author.get("name") or "").strip() if isinstance(author, dict) else str(author or "").strip()
                    if name:
                        authors.append(name)
                    if len(authors) >= 3:
                        break
            raw_subject = work.get("subject")
            if isinstance(raw_subject, list):
                subject = ", ".join(str(s).strip() for s in raw_subject if str(s).strip())
            else:
                subject = str(raw_subject or "").strip()
            parts = [", ".join(authors)]
            if subject:
                parts.append(subject)
            summary = " · ".join(p for p in parts if p)
            hits_by_url[work_url] = PriorArtHit(
                venue="hexagon",
                query=search_term,
                title=title,
                url=work_url,
                date=published,
                summary=summary,
            )

    hits = tuple(hits_by_url.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue="hexagon",
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
    )


def _is_excluded_zenodo_record(record: dict[str, object], excluded_repos: set[str]) -> bool:
    if not excluded_repos:
        return False
    excluded = {r.strip().lower() for r in excluded_repos if r.strip()}
    if not excluded:
        return False
    candidates: list[str] = []
    doi_url = record.get("doi_url")
    if isinstance(doi_url, str):
        candidates.append(doi_url)
    links = record.get("links")
    if isinstance(links, dict):
        for val in links.values():
            if isinstance(val, str):
                candidates.append(val)
    metadata = record.get("metadata")
    if isinstance(metadata, dict):
        related = metadata.get("related_identifiers")
        if isinstance(related, list):
            for entry in related:
                if isinstance(entry, dict):
                    ident = entry.get("identifier") or entry.get("url")
                    if isinstance(ident, str):
                        candidates.append(ident)
                elif isinstance(entry, str):
                    candidates.append(entry)
    return any(_references_excluded_repo(text, excluded) for text in candidates)


def _parse_zenodo_records(
    body: str,
    search_q: str,
    limit: int,
    *,
    excluded_repos: set[str],
) -> list[PriorArtHit]:
    data = json.loads(body)
    if not isinstance(data, dict):
        raise ValueError("Zenodo response must be a JSON object")
    if limit <= 0:
        return []
    hits_obj = data.get("hits")
    if hits_obj is None:
        records: list[object] = []
    elif isinstance(hits_obj, dict):
        raw_hits = hits_obj.get("hits")
        records = raw_hits if isinstance(raw_hits, list) else []
    elif isinstance(hits_obj, list):
        records = hits_obj
    else:
        raise ValueError("Zenodo hits field must be an object or list")

    norm_excluded = {r.strip().lower() for r in excluded_repos if r.strip()}
    hits: list[PriorArtHit] = []
    seen_urls: set[str] = set()
    seen_concepts: set[str] = set()
    for record in records:
        if len(hits) >= limit:
            break
        if not isinstance(record, dict):
            continue
        if norm_excluded and _is_excluded_zenodo_record(record, norm_excluded):
            continue
        concept_key = str(
            record.get("conceptrecid") or record.get("conceptdoi") or record.get("id") or ""
        ).strip().lower()
        if concept_key and concept_key in seen_concepts:
            continue
        metadata = record.get("metadata") if isinstance(record.get("metadata"), dict) else {}
        doi = str(record.get("doi") or metadata.get("doi") or "").strip()
        doi_url = str(record.get("doi_url") or "").strip()
        links = record.get("links") if isinstance(record.get("links"), dict) else {}
        self_html = str(links.get("self_html") or "").strip()
        html_url = str(links.get("html") or "").strip()
        rec_id = str(record.get("id") or "").strip()
        record_url = (
            doi_url
            or (f"https://doi.org/{doi}" if doi else "")
            or self_html
            or html_url
            or (f"https://zenodo.org/records/{rec_id}" if rec_id else "")
        )
        if not record_url or record_url in seen_urls:
            continue
        seen_urls.add(record_url)
        if concept_key:
            seen_concepts.add(concept_key)
        raw_title = " ".join(str(metadata.get("title") or record.get("title") or "").split())
        title = raw_title or doi or rec_id or record_url
        raw_date = str(metadata.get("publication_date") or record.get("created") or "").strip()
        published = raw_date[:10] or None
        raw_creators = metadata.get("creators")
        authors: list[str] = []
        if isinstance(raw_creators, list):
            for creator in raw_creators:
                name = str(creator.get("name") or "").strip() if isinstance(creator, dict) else str(creator or "").strip()
                if name:
                    authors.append(name)
                if len(authors) >= 3:
                    break
        hits.append(
            PriorArtHit(
                venue="zenodo",
                query=search_q,
                title=title,
                url=record_url,
                date=published,
                summary=", ".join(authors),
            )
        )
    return hits


_ZENODO_LUCENE_SPECIAL_RE = re.compile(r"[\s\-+&|!(){}\[\]^~*?:\\/]")


def _format_zenodo_phrase_query(term: str) -> str:
    escaped = term.replace("\\", "\\\\").replace('"', '\\"')
    if _ZENODO_LUCENE_SPECIAL_RE.search(term):
        return f'"{escaped}"'
    return escaped


def _format_zenodo_and_query(term: str) -> str | None:
    tokens = [tok for tok in term.split() if tok]
    if len(tokens) < 2:
        return None
    escaped_tokens = [tok.replace("\\", "\\\\").replace('"', '\\"') for tok in tokens]
    return " AND ".join(f'"{tok}"' for tok in escaped_tokens)


def _check_zenodo(
    terms: list[str],
    *,
    excluded_repos: set[str],
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    delay_seconds: float = ZENODO_REQUEST_DELAY_SECONDS,
    sleep: Callable[[float], None] = time.sleep,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="zenodo", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    norm_excluded = {r.strip().lower() for r in excluded_repos if r.strip()}
    excluded_key = ",".join(sorted(norm_excluded))
    fetch_size = max(limit * 2, 10)
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0
    made_zenodo_request = False
    use_process_backoff = transport is default_transport
    block_reason: str | None = (
        "Zenodo backoff" if (use_process_backoff and _is_process_backed_off("zenodo", cache_dir)) else None
    )

    def request_index(url: str) -> HttpResponse | None:
        nonlocal block_reason, timed_out
        req_timeout = _effective_timeout(timeout, deadline)
        if req_timeout is None:
            timed_out = True
            errors.append("wall-clock timeout exceeded")
            return None
        try:
            response = transport("GET", url, headers, req_timeout)
        except RuntimeError as exc:
            block_reason = f"Zenodo {exc}"
            return None
        if response.status in (403, 429, 502, 503, 504):
            block_reason = f"Zenodo HTTP {response.status}"
            if use_process_backoff:
                _set_process_backoff("zenodo", _parse_retry_after(response.headers), cache_dir=cache_dir)
            return None
        return response

    for term in terms:
        search_q = _format_zenodo_phrase_query(term)
        queries_run.append(search_q)
        cache_key = f"v2:{limit}:{excluded_key}:{search_q}"

        term_hits = _read_cached_hits(
            cache_dir, "zenodo", "zenodo", ZENODO_CACHE_TTL_SECONDS, cache_key, search_q
        )
        if term_hits is None:
            if block_reason is None:
                if made_zenodo_request and delay_seconds > 0:
                    sleep(delay_seconds)
                made_zenodo_request = True
                url = f"{ZENODO_API_URL}?q={quote_plus(search_q)}&sort=mostrecent&size={fetch_size}"
                resp = request_index(url)
                if timed_out:
                    break
                if resp is not None and resp.status == 200:
                    try:
                        term_hits = _parse_zenodo_records(
                            resp.body, search_q, limit, excluded_repos=norm_excluded
                        )
                    except (json.JSONDecodeError, ValueError) as exc:
                        errors.append(f"JSON parse error for {search_q}: {exc}")
                        continue
                    and_q = _format_zenodo_and_query(term) if not term_hits else None
                    if and_q is not None:
                        if delay_seconds > 0:
                            sleep(delay_seconds)
                        and_url = f"{ZENODO_API_URL}?q={quote_plus(and_q)}&sort=mostrecent&size={fetch_size}"
                        and_resp = request_index(and_url)
                        if timed_out:
                            break
                        if and_resp is None:
                            term_hits = None
                        elif and_resp.status == 200:
                            try:
                                term_hits = _parse_zenodo_records(
                                    and_resp.body, and_q, limit, excluded_repos=norm_excluded
                                )
                            except (json.JSONDecodeError, ValueError) as exc:
                                errors.append(f"JSON parse error for {and_q}: {exc}")
                                continue
                        else:
                            errors.append(_format_http_error(and_resp.status, and_q))
                            continue
                    if term_hits is not None:
                        _write_cached_hits(cache_dir, "zenodo", cache_key, "zenodo", term_hits)
                elif resp is not None:
                    errors.append(_format_http_error(resp.status, search_q))
                    continue

            if term_hits is None:
                req_timeout = _effective_timeout(timeout, deadline)
                if req_timeout is None:
                    timed_out = True
                    errors.append("wall-clock timeout exceeded")
                    break
                dc_query = _datacite_query(term)
                dc_url = (
                    f"{DATACITE_API_URL}?prefix={ZENODO_DOI_PREFIX}"
                    f"&query={quote_plus(dc_query)}&page%5Bsize%5D={fetch_size}&sort=-created"
                )
                error_prefix = f"{block_reason}; " if block_reason else ""
                try:
                    dc_resp = transport("GET", dc_url, headers, req_timeout)
                except RuntimeError as exc:
                    errors.append(f"{error_prefix}DataCite fallback: {exc}")
                    continue
                if dc_resp.status != 200:
                    errors.append(f"{error_prefix}DataCite fallback {_format_http_error(dc_resp.status, search_q)}")
                    continue
                try:
                    term_hits = _parse_datacite_hits(
                        dc_resp.body,
                        search_q,
                        limit,
                        venue="zenodo",
                        doi_prefix=ZENODO_DOI_PREFIX,
                        excluded_repos=norm_excluded,
                    )
                except (json.JSONDecodeError, ValueError) as exc:
                    errors.append(f"{error_prefix}DataCite JSON parse error for {search_q}: {exc}")
                    continue
                _write_cached_hits(cache_dir, "zenodo", cache_key, "datacite", term_hits)

        succeeded += 1
        for hit in term_hits:
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
        return VenueResult(
            venue="zenodo",
            status=status,
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="zenodo", status="ok", queries_run=tuple(queries_run), hits=hits)


_MINER_FOLD_CHAR_MAP = str.maketrans(
    {
        "\u2018": "'",
        "\u2019": "'",
        "\u02bc": "'",
        "\u201c": '"',
        "\u201d": '"',
        "\u0142": "l",
        "\u0141": "l",
        "\u00f8": "o",
        "\u00d8": "o",
        "\u00df": "ss",
        "\u0111": "d",
        "\u0110": "d",
        "\u00e6": "ae",
        "\u00c6": "ae",
        "\u0153": "oe",
        "\u0152": "oe",
    }
)
_MINER_DASH_RE = re.compile(r"[\u2010-\u2015\u2212]|--+")
_MINER_STOPWORDS = frozenset(
    {
        "the", "and", "for", "with", "from", "into", "that", "this",
        "over", "under", "are", "was", "not",
    }
)
_MD_TABLE_SEP_RE = re.compile(r"^\|?(?:\s*:?-+:?\s*\|)+\s*:?-+:?\s*\|?$")
_MD_LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+")
_CAMEL_SPLIT_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")


@dataclasses.dataclass(frozen=True)
class _MinerIndexEntry:
    repo: str
    title: str
    url: str
    summary: str
    folded: str


def _fold_match_text(text: str) -> str:
    translated = " ".join(str(text or "").split()).translate(_MINER_FOLD_CHAR_MAP)
    nfkd = unicodedata.normalize("NFKD", translated)
    stripped = "".join(ch for ch in nfkd if not unicodedata.combining(ch))
    return _MINER_DASH_RE.sub("-", stripped).lower()


def _clean_isitsolved_snippet(raw: str) -> str:
    cleaned = raw.replace("**", "").replace("__", "").replace("`", "")
    return " ".join(cleaned.split())[:200]


def _parse_isitsolved_results(data: dict[str, object], term: str, limit: int) -> list[PriorArtHit]:
    if limit <= 0:
        return []
    raw_results = data.get("results")
    if not isinstance(raw_results, list):
        return []
    hits: list[PriorArtHit] = []
    seen_urls: set[str] = set()
    for item in raw_results:
        if len(hits) >= limit:
            break
        if not isinstance(item, dict):
            continue
        raw_url = str(item.get("url") or "").strip()
        if raw_url.startswith("/"):
            raw_url = f"{ISITSOLVED_BASE_URL}{raw_url}"
        if not raw_url or raw_url in seen_urls:
            continue
        seen_urls.add(raw_url)
        kind = " ".join(str(item.get("kind") or "").split())
        item_id = " ".join(str(item.get("id") or "").split())
        title = " ".join(str(item.get("title") or "").split()) or item_id or raw_url
        clean_snippet = _clean_isitsolved_snippet(str(item.get("snippet") or ""))
        if kind and item_id:
            tag = f"[{kind} {item_id}]"
        elif kind or item_id:
            tag = f"[{kind or item_id}]"
        else:
            tag = ""
        summary = f"{tag} {clean_snippet}".strip()
        hits.append(
            PriorArtHit(
                venue="isitsolved",
                query=term,
                title=title,
                url=raw_url,
                date=None,
                summary=summary,
            )
        )
    return hits


def _check_isitsolved(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="isitsolved", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    timed_out = False
    succeeded = 0

    for term in terms:
        queries_run.append(term)
        res = _fetch_cached_json(
            url=f"{ISITSOLVED_API_URL}?q={quote_plus(term)}",
            headers=headers,
            bucket="isitsolved",
            cache_key=f"{limit}:{term}",
            ttl_seconds=ISITSOLVED_CACHE_TTL_SECONDS,
            label=term,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            deadline=deadline,
            expected_type=dict,
        )
        if res.error is not None or not isinstance(res.data, dict):
            errors.append(res.error or f"failed to fetch {term}")
            if res.timed_out:
                timed_out = True
                break
            continue

        succeeded += 1
        for hit in _parse_isitsolved_results(res.data, term, limit):
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    status = "ok"
    if errors:
        status = "partial" if (timed_out and succeeded > 0) else "error"
    return VenueResult(
        venue="isitsolved",
        status=status,
        queries_run=tuple(queries_run),
        hits=hits,
        error="; ".join(errors) if errors else None,
    )


def _extract_qiqcop_records(parsed: object) -> list[object]:
    if isinstance(parsed, dict):
        problems = parsed.get("problems")
        if isinstance(problems, list):
            if any(isinstance(item, dict) for item in problems):
                return problems
            raise ValueError("qiqcop/index.json parsed 0 problems")
    raise ValueError("QIQCOP response must be a JSON object with a 'problems' list")


def _validate_qiqcop_payload(parsed: object) -> object:
    _extract_qiqcop_records(parsed)
    return parsed


def _check_qiqcop(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    """Query QIQCOP Zoo (qiqc-op.com/api/index.json) for solved/non-open quantum problems."""
    if not terms:
        return VenueResult(venue="qiqcop", status="skipped", queries_run=(), hits=())

    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    res = _fetch_cached_json(
        url=QIQCOP_API_URL,
        headers=headers,
        bucket="qiqcop",
        cache_key=QIQCOP_API_URL,
        ttl_seconds=QIQCOP_CACHE_TTL_SECONDS,
        label="qiqcop/index.json",
        timeout=timeout,
        transport=transport,
        cache_dir=cache_dir,
        deadline=deadline,
        use_etag=True,
        expected_type=dict,
        transform=_validate_qiqcop_payload,
    )
    if res.error is not None or not isinstance(res.data, dict):
        return VenueResult(
            venue="qiqcop",
            status="error",
            queries_run=(QIQCOP_API_URL,),
            hits=(),
            error=res.error or "failed to fetch qiqcop/index.json",
        )
    records = _extract_qiqcop_records(res.data)
    fetched_at = res.fetched_at

    total_count = 0
    # (primary_folded, full_folded, hit_template_fields)
    non_open_entries: list[tuple[str, str, str, str, str | None, str]] = []
    for item in records:
        if not isinstance(item, dict):
            continue
        total_count += 1
        status = " ".join(str(item.get("status") or "").split())
        if status.lower() == "unsolved":
            continue
        prob_id = " ".join(str(item.get("id") or "").split())
        ulid = " ".join(str(item.get("ulid") or "").split())
        raw_title = " ".join(str(item.get("title") or "").split()) or prob_id or ulid
        raw_aliases = item.get("aliases")
        aliases = (
            [" ".join(str(a).split()) for a in raw_aliases if isinstance(a, str) and a.strip()]
            if isinstance(raw_aliases, list)
            else []
        )
        raw_fields = item.get("fields")
        fields = (
            [" ".join(str(f).split()) for f in raw_fields if isinstance(f, str) and f.strip()]
            if isinstance(raw_fields, list)
            else []
        )
        raw_topics = item.get("topics")
        topics = (
            [" ".join(str(t).split()) for t in raw_topics if isinstance(t, str) and t.strip()]
            if isinstance(raw_topics, list)
            else []
        )
        statement = " ".join(str(item.get("statement") or "").split())
        raw_url = str(item.get("url") or "").strip()
        if raw_url.startswith("/"):
            hit_url = f"{QIQCOP_WEB_BASE}{raw_url}"
        elif raw_url:
            hit_url = raw_url
        elif prob_id:
            hit_url = f"{QIQCOP_WEB_BASE}/problem/{quote(prob_id, safe='._-')}/"
        else:
            hit_url = QIQCOP_WEB_BASE
        hit_date = str(item.get("updated") or item.get("created") or "").strip()[:10] or None
        status_label = status or "non-open"
        if prob_id and not raw_title.lower().startswith(prob_id.lower()):
            display_title = f"[{status_label}] {prob_id}: {raw_title}"
        else:
            display_title = f"[{status_label}] {raw_title}"
        summary_parts = [f"status={status_label}"]
        if fields:
            summary_parts.append(f"fields={', '.join(fields[:3])}")
        if statement:
            summary_parts.append(statement[:160])
        summary = " · ".join(summary_parts)[:240]
        primary_folded = _fold_match_text(" ".join([prob_id, ulid, raw_title, *aliases]))
        full_folded = _fold_match_text(
            " ".join([prob_id, ulid, raw_title, *aliases, *fields, *topics, statement[:1000]])
        )
        non_open_entries.append((primary_folded, full_folded, display_title, hit_url, hit_date, summary))

    hits_by_url: dict[str, PriorArtHit] = {}
    if limit > 0:
        for term in terms:
            matched_for_term: list[tuple[str, str, str | None, str]] = []
            matched_urls: set[str] = set()
            for primary_folded, _full_folded, title, hit_url, hit_date, summary in non_open_entries:
                if len(matched_for_term) >= limit:
                    break
                if _term_matches_miner_entry(term, primary_folded) and hit_url not in matched_urls:
                    matched_urls.add(hit_url)
                    matched_for_term.append((title, hit_url, hit_date, summary))
            if len(matched_for_term) < limit:
                for _primary_folded, full_folded, title, hit_url, hit_date, summary in non_open_entries:
                    if len(matched_for_term) >= limit:
                        break
                    if hit_url not in matched_urls and _term_matches_miner_entry(term, full_folded):
                        matched_urls.add(hit_url)
                        matched_for_term.append((title, hit_url, hit_date, summary))
            for title, hit_url, hit_date, summary in matched_for_term:
                if hit_url not in hits_by_url:
                    hits_by_url[hit_url] = PriorArtHit(
                        venue="qiqcop",
                        query=term,
                        title=title,
                        url=hit_url,
                        date=hit_date,
                        summary=summary,
                    )

    coverage = f"{len(non_open_entries)}/{total_count} non-open"
    return VenueResult(
        venue="qiqcop",
        status="ok",
        queries_run=(QIQCOP_API_URL,),
        hits=tuple(hits_by_url.values()),
        coverage=coverage,
        fetched_at=fetched_at,
    )


def _validate_airr_payload(parsed: object) -> object:
    if not isinstance(parsed, list):
        raise ValueError("AIRR response must be a JSON list of papers")
    slimmed: list[dict[str, object]] = []
    for item in parsed:
        if not isinstance(item, dict):
            continue
        paper_id = str(item.get("id") or "").strip()
        title = str(item.get("title") or "").strip()
        if not (paper_id or title):
            continue
        slimmed.append(
            {
                "id": paper_id,
                "title": title,
                "abstract": str(item.get("abstract") or "")[:4000],
                "keywords": item.get("keywords") if isinstance(item.get("keywords"), list) else [],
                "subjects": item.get("subjects") if isinstance(item.get("subjects"), list) else [],
                "status": str(item.get("status") or ""),
                "date": str(item.get("date") or ""),
                "timestamp_iso": str(item.get("timestamp_iso") or ""),
                "url": str(item.get("url") or ""),
            }
        )
    if not slimmed:
        raise ValueError("airr/search-index.json parsed 0 papers")
    return slimmed


def _check_airr(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    deadline: float | None = None,
) -> VenueResult:
    """Query AIRR.SCIENCE (airr.science/assets/search-index.json) for AI-assisted preprints."""
    if not terms:
        return VenueResult(venue="airr", status="skipped", queries_run=(), hits=())

    res = _fetch_cached_json(
        url=AIRR_API_URL,
        headers={"Accept": "application/json", "User-Agent": "truth-mines-prior-art-check/1.0"},
        bucket="airr",
        cache_key=AIRR_API_URL,
        ttl_seconds=AIRR_CACHE_TTL_SECONDS,
        label="airr/search-index.json",
        timeout=timeout,
        transport=transport,
        cache_dir=cache_dir,
        deadline=deadline,
        use_etag=True,
        expected_type=list,
        transform=_validate_airr_payload,
    )
    if res.error is not None or not isinstance(res.data, list):
        return VenueResult(
            venue="airr",
            status="error",
            queries_run=(AIRR_API_URL,),
            hits=(),
            error=res.error or "failed to fetch airr/search-index.json",
        )
    records = res.data
    fetched_at = res.fetched_at

    total_count = 0
    active_entries: list[tuple[str, str, str, str, str | None, str]] = []
    for item in records:
        if not isinstance(item, dict):
            continue
        total_count += 1
        status = " ".join(str(item.get("status") or "").split())
        if status.lower() == "withdrawn":
            continue
        paper_id = " ".join(str(item.get("id") or "").split())
        raw_title = " ".join(str(item.get("title") or "").split()) or paper_id
        raw_keywords = item.get("keywords")
        keywords = (
            [" ".join(str(k).split()) for k in raw_keywords if isinstance(k, str) and k.strip()]
            if isinstance(raw_keywords, list)
            else []
        )
        raw_subjects = item.get("subjects")
        subjects = (
            [" ".join(str(s).split()) for s in raw_subjects if isinstance(s, str) and s.strip()]
            if isinstance(raw_subjects, list)
            else []
        )
        abstract = " ".join(str(item.get("abstract") or "").split())
        raw_url = str(item.get("url") or "").strip()
        if raw_url.startswith("/"):
            hit_url = f"{AIRR_WEB_BASE}{raw_url}"
        elif raw_url:
            hit_url = raw_url
        elif paper_id:
            hit_url = f"{AIRR_WEB_BASE}/papers/{quote(paper_id, safe='._-')}/"
        else:
            hit_url = AIRR_WEB_BASE
        hit_date = str(item.get("date") or item.get("timestamp_iso") or "").strip()[:10] or None
        status_label = status or "paper"
        display_title = f"[{status_label}] {raw_title}"
        summary_parts = [p for p in (paper_id, f"status={status_label}") if p]
        if subjects:
            summary_parts.append(f"subjects={', '.join(subjects[:3])}")
        if abstract:
            summary_parts.append(abstract[:160])
        summary = " · ".join(summary_parts)[:240]
        primary_folded = _fold_match_text(" ".join([paper_id, raw_title, *keywords]))
        full_folded = _fold_match_text(" ".join([paper_id, raw_title, *keywords, *subjects, abstract]))
        active_entries.append((primary_folded, full_folded, display_title, hit_url, hit_date, summary))

    hits_by_url: dict[str, PriorArtHit] = {}
    if limit > 0:
        for term in terms:
            matched_for_term: list[tuple[str, str, str | None, str]] = []
            matched_urls: set[str] = set()
            for primary_folded, _full_folded, title, hit_url, hit_date, summary in active_entries:
                if len(matched_for_term) >= limit:
                    break
                if _term_matches_miner_entry(term, primary_folded) and hit_url not in matched_urls:
                    matched_urls.add(hit_url)
                    matched_for_term.append((title, hit_url, hit_date, summary))
            if len(matched_for_term) < limit:
                for _primary_folded, full_folded, title, hit_url, hit_date, summary in active_entries:
                    if len(matched_for_term) >= limit:
                        break
                    if hit_url not in matched_urls and _term_matches_miner_entry(term, full_folded):
                        matched_urls.add(hit_url)
                        matched_for_term.append((title, hit_url, hit_date, summary))
            for title, hit_url, hit_date, summary in matched_for_term:
                if hit_url not in hits_by_url:
                    hits_by_url[hit_url] = PriorArtHit(
                        venue="airr",
                        query=term,
                        title=title,
                        url=hit_url,
                        date=hit_date,
                        summary=summary,
                    )

    coverage = f"{len(active_entries)}/{total_count} active"
    return VenueResult(
        venue="airr",
        status="ok",
        queries_run=(AIRR_API_URL,),
        hits=tuple(hits_by_url.values()),
        coverage=coverage,
        fetched_at=fetched_at,
    )


def _iter_miner_chunks(text: str) -> list[tuple[int, str]]:
    """Split a miner index (Markdown, HTML, JS, or Lean) into line-anchored chunks."""
    lines = text.splitlines()
    chunks: list[tuple[int, str]] = []
    buf: list[str] = []
    buf_start = 0

    def flush() -> None:
        nonlocal buf_start
        if buf:
            chunks.append((buf_start, "\n".join(buf)))
            buf.clear()
            buf_start = 0

    total = len(lines)
    idx = 0
    while idx < total:
        line = lines[idx]
        lineno = idx + 1
        stripped = line.strip()
        if not stripped:
            flush()
            idx += 1
            continue
        if stripped.startswith("|"):
            flush()
            if _MD_TABLE_SEP_RE.match(stripped):
                idx += 1
                continue
            if idx + 1 < total and _MD_TABLE_SEP_RE.match(lines[idx + 1].strip()):
                idx += 2
                continue
            chunks.append((lineno, stripped))
            idx += 1
            continue
        if stripped.startswith("#") or stripped.startswith("import "):
            flush()
            chunks.append((lineno, stripped))
            idx += 1
            continue
        lower_s = stripped.lower()
        if _MD_LIST_ITEM_RE.match(line) or "<td" in lower_s or "<tr" in lower_s:
            flush()
        if not buf:
            buf_start = lineno
        buf.append(stripped)
        if (
            "</td>" in lower_s
            or "</tr>" in lower_s
            or stripped in ("}", "},", "};", "]", "],", "];")
            or len(buf) >= 20
        ):
            flush()
        idx += 1
    flush()
    return chunks


def _parse_miner_index(index_text: str, repo: str, index_path: str) -> list[_MinerIndexEntry]:
    quoted_path = quote(index_path.strip().lstrip("/"), safe="/._-~")
    entries: list[_MinerIndexEntry] = []
    for start_lineno, raw_chunk in _iter_miner_chunks(index_text):
        chunk = html.unescape(raw_chunk)
        folded = _fold_match_text(f"{chunk} {_CAMEL_SPLIT_RE.sub(' ', chunk).replace('_', ' ')}")
        if not folded:
            continue
        url = f"https://github.com/{repo}/blob/HEAD/{quoted_path}#L{start_lineno}"
        title = f"{repo}/{index_path}:L{start_lineno}"
        summary = " ".join(chunk.split()).replace("|", "·")[:240]
        entries.append(
            _MinerIndexEntry(
                repo=repo,
                title=title,
                url=url,
                summary=summary,
                folded=folded,
            )
        )
    return entries


def _term_matches_miner_entry(term: str, folded_text: str) -> bool:
    folded_term = _fold_match_text(term)
    if not folded_term or not folded_text:
        return False
    if re.fullmatch(r"\d+", folded_term):
        return bool(re.search(rf"(?<!\d){re.escape(folded_term)}(?!\d)", folded_text))
    prefix = r"(?<![a-z0-9])" if folded_term[0].isalnum() else ""
    suffix = r"(?![a-z0-9])" if folded_term[-1].isalnum() else ""
    if re.search(rf"{prefix}{re.escape(folded_term)}{suffix}", folded_text):
        return True
    raw_tokens = [tok for tok in re.findall(r"[a-z0-9]+", folded_term) if len(tok) >= 3]
    if not raw_tokens:
        return False
    non_stop = [tok for tok in raw_tokens if tok not in _MINER_STOPWORDS]
    tokens = non_stop or raw_tokens
    for tok in tokens:
        if tok.isdigit():
            if not re.search(rf"(?<!\d){re.escape(tok)}(?!\d)", folded_text):
                return False
        else:
            plural = "s?" if len(tok) >= 4 else ""
            if not re.search(rf"(?<![a-z0-9]){re.escape(tok)}{plural}(?![a-z0-9])", folded_text):
                return False
    return True


def _check_live_miners(
    terms: list[str],
    *,
    excluded_repos: set[str],
    token: str | None = None,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    watched_repos: Sequence[tuple[str, str]] = WATCHED_MINER_REPOS,
    deadline: float | None = None,
) -> VenueResult:
    active_repos = [
        (repo.strip(), path.strip().lstrip("/"))
        for repo, path in watched_repos
        if repo.strip() and path.strip() and repo.strip().lower() not in excluded_repos
    ]
    if not terms or not active_repos:
        return VenueResult(venue="live_miners", status="skipped", queries_run=(), hits=())

    queries_run = [f"{repo}/{index_path}" for repo, index_path in active_repos]
    parsed_entries: list[_MinerIndexEntry] = []
    errors: list[str] = []
    fetched_ok = 0
    latest_fetched_at: str | None = None

    def fetch_one(item: tuple[str, str]) -> tuple[str, str, str | None, str | None, str | None]:
        repo, index_path = item

        def _validate_non_empty(raw_body: str) -> tuple[object, str]:
            if not raw_body.strip():
                raise ValueError(f"{repo}/{index_path}: empty index")
            return raw_body, raw_body

        body, fetched_at, err = _fetch_github_raw_file(
            repo,
            index_path,
            token=token,
            timeout=timeout,
            transport=transport,
            cache_dir=cache_dir,
            bucket="live_miners_index",
            ttl_seconds=LIVE_MINERS_CACHE_TTL_SECONDS,
            deadline=deadline,
            validate_and_serialize=_validate_non_empty,
        )
        return repo, index_path, body, fetched_at, err

    if transport is default_transport and len(active_repos) > 1:
        fetched_rows = _run_parallel_bounded(
            [lambda item=item: fetch_one(item) for item in active_repos],
            max_workers=4,
            deadline=deadline,
            name_prefix="prior-art-miner",
            on_timeout=lambda idx: (
                active_repos[idx][0],
                active_repos[idx][1],
                None,
                None,
                f"{active_repos[idx][0]}/{active_repos[idx][1]}: wall-clock timeout exceeded",
            ),
            on_error=lambda idx, exc: (
                active_repos[idx][0],
                active_repos[idx][1],
                None,
                None,
                f"{active_repos[idx][0]}/{active_repos[idx][1]}: unexpected error ({type(exc).__name__})",
            ),
        )
    else:
        fetched_rows = [fetch_one(item) for item in active_repos]

    for repo, index_path, body, fetched_at, err in fetched_rows:
        if err is not None or body is None:
            errors.append(err or f"{repo}/{index_path}: fetch failed")
            continue
        fetched_ok += 1
        if fetched_at:
            latest_fetched_at = fetched_at
        parsed_entries.extend(_parse_miner_index(body, repo, index_path))

    total_repos = len(active_repos)
    coverage = f"{fetched_ok}/{total_repos}"
    if fetched_ok == 0:
        return VenueResult(
            venue="live_miners",
            status="error",
            queries_run=tuple(queries_run),
            hits=(),
            error="; ".join(errors).replace("|", ";") or "all watched miner repositories failed",
            coverage=coverage,
            fetched_at=latest_fetched_at,
        )

    hits_by_key: dict[tuple[str, str], PriorArtHit] = {}
    if limit > 0:
        for term in terms:
            term_count = 0
            for entry in parsed_entries:
                if term_count >= limit:
                    break
                if not _term_matches_miner_entry(term, entry.folded):
                    continue
                term_count += 1
                dedupe_key = (entry.url, entry.title)
                if dedupe_key not in hits_by_key:
                    hits_by_key[dedupe_key] = PriorArtHit(
                        venue="live_miners",
                        query=term,
                        title=entry.title,
                        url=entry.url,
                        date=None,
                        summary=entry.summary,
                    )

    error_note = "; ".join(errors).replace("|", ";") if errors else None
    status = "ok" if fetched_ok * 2 > total_repos else "partial"
    return VenueResult(
        venue="live_miners",
        status=status,
        queries_run=tuple(queries_run),
        hits=tuple(hits_by_key.values()),
        error=error_note,
        coverage=coverage,
        fetched_at=latest_fetched_at,
    )


_PRIOR_ART_TERMS_COMMENT_RE = re.compile(
    r"^[ \t]*<!--\s*prior-art-terms:\s*(\{[^\r\n]*\})\s*-->[ \t]*$",
    re.MULTILINE,
)
_PRIOR_ART_HEADING_RE = re.compile(r"^(#{1,6})\s+prior-art\s+check\b", re.IGNORECASE)
_ANY_HEADING_RE = re.compile(r"^(#{1,6})\s+\S")
_PR_ARXIV_ID_RE = re.compile(r"\barXiv:\s*(\d{4}\.\d{4,5}(?:v\d+)?)\b", re.IGNORECASE)
_PR_DECL_RE = re.compile(
    r"\b(?:OeisA\d{6}\.[A-Za-z0-9_]+|Erdos\d+\.[A-Za-z0-9_]+|FormalConjectures\.[A-Za-z0-9_.]+)\b"
)
_PR_ERDOS_RE = re.compile(
    r"\bErd[oőö]s\s*(?:problem\s*|conjecture\s*)?(?:#\s*|problem\s+)(\d{1,4})\b",
    re.IGNORECASE,
)
_PR_DOI_RE = re.compile(r"\b(10\.\d{4,9}/[^\s<>\"'\)\],;]+)")
_PR_QIQCOP_URL_RE = re.compile(r"qiqc-op\.com/problem/([A-Za-z0-9._-]+)", re.IGNORECASE)
_PR_QIQCOP_ID_RE = re.compile(r"\b((?:QIQCOP|QEC)-\d+)\b", re.IGNORECASE)
_PR_AIRR_ID_RE = re.compile(r"\b(ARR-20\d{2}-[A-Z0-9]{8,})\b", re.IGNORECASE)
_PR_HEADING_FALLBACK_RE = re.compile(r"^[ \t]*#{1,2}[ \t]+(.+?)[ \t]*#*[ \t]*$", re.MULTILINE)
_PR_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\([^)]+\)")
_PR_GENERIC_HEADINGS = frozenset(
    {
        "summary",
        "overview",
        "motivation",
        "background",
        "changes",
        "verification",
        "testing",
        "tests",
        "notes",
        "references",
        "prior-art check",
        "context",
        "details",
        "description",
        "checklist",
        "results",
        "proof",
        "implementation",
        "status",
        "problem",
        "statement",
    }
)


def _strip_prior_art_section(text: str) -> str:
    """Remove pasted `## Prior-art check` sections and term-marker lines before scanning prose for IDs."""
    out: list[str] = []
    skip_heading_level: int | None = None
    for line in (text or "").splitlines():
        m_pa = _PRIOR_ART_HEADING_RE.match(line.strip())
        if m_pa:
            skip_heading_level = len(m_pa.group(1))
            continue
        if skip_heading_level is not None:
            m_h = _ANY_HEADING_RE.match(line.strip())
            if m_h and len(m_h.group(1)) <= skip_heading_level:
                skip_heading_level = None
            else:
                continue
        if _PRIOR_ART_TERMS_COMMENT_RE.match(line):
            continue
        out.append(line)
    return "\n".join(out)


def _sanitize_extracted_terms(values: object, *, max_items: int = 5) -> list[str]:
    if not isinstance(values, (list, tuple)):
        return []
    cleaned: list[str] = []
    for item in values:
        if not isinstance(item, str):
            continue
        s = " ".join(ch for ch in item.strip().splitlines() if ch.strip()).strip()
        s = re.sub(r"[\x00-\x1f\x7f]", "", s).strip()
        if s and len(s) <= 120:
            cleaned.append(s)
    return _dedupe_preserve(cleaned)[:max_items]


def _cap_total_terms(
    queries: list[str],
    decls: list[str],
    consts: list[str],
    *,
    max_total: int,
) -> tuple[list[str], list[str], list[str]]:
    if max_total <= 0 or len(queries) + len(decls) + len(consts) <= max_total:
        return queries, decls, consts
    picked_q: list[str] = []
    picked_d: list[str] = []
    picked_c: list[str] = []
    buckets: list[tuple[list[str], list[str]]] = [
        (decls, picked_d),
        (queries, picked_q),
        (consts, picked_c),
    ]
    idx = 0
    total = 0
    while total < max_total:
        progressed = False
        for src, dst in buckets:
            if idx < len(src) and total < max_total:
                dst.append(src[idx])
                total += 1
                progressed = True
        if not progressed:
            break
        idx += 1
    return picked_q, picked_d, picked_c


def extract_terms_from_pr_body(
    text: str, *, max_per_kind: int = 5, max_total: int = 6
) -> tuple[list[str], list[str], list[str]]:
    """Extract prior-art search terms strictly from a PR body (never comments/reviews).

    Priority:
    1. Last standalone machine-readable `<!-- prior-art-terms: {...} -->` JSON comment.
    2. Always merge unambiguous external identifiers (OEIS, Erdős #, arXiv, DOI, QIQCOP,
       FormalConjectures decls) found in PR prose outside any `## Prior-art check` section.
    3. If neither yielded any terms, fall back to the first non-generic `#` / `##` heading.
    """
    queries: list[str] = []
    decls: list[str] = []
    consts: list[str] = []

    raw_text = text or ""
    for match in reversed(list(_PRIOR_ART_TERMS_COMMENT_RE.finditer(raw_text))):
        try:
            payload = json.loads(match.group(1))
        except (json.JSONDecodeError, ValueError, RecursionError):
            continue
        if not isinstance(payload, dict):
            continue
        q_part = _sanitize_extracted_terms(payload.get("queries"), max_items=max_per_kind)
        d_part = _sanitize_extracted_terms(payload.get("declarations"), max_items=max_per_kind)
        c_part = _sanitize_extracted_terms(payload.get("constants"), max_items=max_per_kind)
        if q_part or d_part or c_part:
            queries.extend(q_part)
            decls.extend(d_part)
            consts.extend(c_part)
            break

    prose_text = _strip_prior_art_section(raw_text)
    for m in _OEIS_ID_RE.finditer(prose_text):
        queries.append(m.group(1).upper())
    for m in _PR_ERDOS_RE.finditer(prose_text):
        queries.append(f"Erdos #{int(m.group(1))}")
    for m in _PR_ARXIV_ID_RE.finditer(prose_text):
        queries.append(m.group(1))
    for m in _PR_DOI_RE.finditer(prose_text):
        doi = m.group(1).rstrip(".,;:)")
        if doi and len(doi) <= 120:
            queries.append(doi)
    for m in _PR_QIQCOP_URL_RE.finditer(prose_text):
        qid = m.group(1).rstrip(".,;:)")
        if qid:
            queries.append(qid)
    for m in _PR_QIQCOP_ID_RE.finditer(prose_text):
        queries.append(m.group(1).upper())
    for m in _PR_AIRR_ID_RE.finditer(prose_text):
        queries.append(m.group(1).upper())
    for m in _PR_DECL_RE.finditer(prose_text):
        decls.append(m.group(0))

    if not (queries or decls or consts):
        for m in _PR_HEADING_FALLBACK_RE.finditer(prose_text):
            cleaned = _PR_MD_LINK_RE.sub(r"\1", m.group(1))
            cleaned = cleaned.replace("**", "").replace("__", "").replace("`", "").replace("*", "")
            cleaned = " ".join(cleaned.split()).strip()
            if 6 <= len(cleaned) <= 120 and cleaned.lower() not in _PR_GENERIC_HEADINGS:
                queries.append(cleaned)
                break

    return _cap_total_terms(
        _dedupe_preserve(queries)[:max_per_kind],
        _dedupe_preserve(decls)[:max_per_kind],
        _dedupe_preserve(consts)[:max_per_kind],
        max_total=max_total,
    )


def _safe_run_venue(name: str, fn: Callable[[], VenueResult]) -> VenueResult:
    try:
        return fn()
    except Exception as exc:
        return VenueResult(
            venue=name,
            status="error",
            queries_run=(),
            hits=(),
            error=f"unexpected error ({type(exc).__name__})",
        )


def run_prior_art_check(
    *,
    queries: list[str] | None = None,
    declarations: list[str] | None = None,
    constants: list[str] | None = None,
    upstream_repo: str = DEFAULT_UPSTREAM_REPO,
    excluded_repos: list[str] | None = None,
    excluded_source_repos: list[str] | None = None,
    excluded_urls: list[str] | None = None,
    token: str | None = None,
    openalex_api_key: str | None = None,
    limit: int = DEFAULT_LIMIT,
    timeout: int = 20,
    wall_timeout: int | None = None,
    live: bool = False,
    include_arxiv: bool = True,
    include_openalex: bool = True,
    include_hexagon: bool = True,
    include_zenodo: bool = True,
    skip_erdosproblems: bool = False,
    skip_isitsolved: bool = False,
    skip_qiqcop: bool = False,
    skip_airr: bool = False,
    skip_live_miners: bool = False,
    use_cache: bool | None = None,
    cache_dir: Path | None = None,
    arxiv_delay: float | None = None,
    zenodo_delay: float | None = None,
    github_delay: float = 0.0,
    sleep: Callable[[float], None] = time.sleep,
    transport: Transport = default_transport,
    checked_at: str | None = None,
) -> PriorArtReport:
    norm_queries = _dedupe_preserve(queries or [])
    norm_decls = _dedupe_preserve(declarations or [])
    norm_consts = _dedupe_preserve(constants or [])
    norm_excluded = sorted({r.strip().lower() for r in (excluded_repos or []) if r.strip()})
    excluded_set = set(norm_excluded)
    norm_source_excluded = sorted({r.strip().lower() for r in (excluded_source_repos or []) if r.strip()})
    source_excluded_set = excluded_set | set(norm_source_excluded)
    norm_excluded_urls = sorted({_normalize_url(u) for u in (excluded_urls or []) if u.strip()})
    excluded_url_set = set(norm_excluded_urls)

    if live:
        include_zenodo = False
        timeout = min(timeout, 12)
        effective_wall_timeout = LIVE_WALL_TIMEOUT_SECONDS if wall_timeout is None else wall_timeout
    else:
        effective_wall_timeout = DEFAULT_WALL_TIMEOUT_SECONDS if wall_timeout is None else wall_timeout

    if wall_timeout is not None and wall_timeout > 0:
        deadline: float | None = time.monotonic() + wall_timeout
    elif effective_wall_timeout > 0 and transport is default_transport:
        deadline = time.monotonic() + effective_wall_timeout
    else:
        deadline = None

    resolved_token = _resolve_github_token(token)
    resolved_openalex_key = _resolve_openalex_api_key(openalex_api_key)
    cache_enabled = (transport is default_transport) if use_cache is None else use_cache
    active_cache_dir = (cache_dir or _default_cache_dir()) if cache_enabled else None
    backoff_cache_dir = (
        (cache_dir or _default_cache_dir())
        if (transport is default_transport and (cache_dir is not None or urlopen is _STDLIB_URLOPEN))
        else active_cache_dir
    )
    effective_arxiv_delay = (
        (ARXIV_REQUEST_DELAY_SECONDS if transport is default_transport else 0.0)
        if arxiv_delay is None
        else arxiv_delay
    )
    effective_zenodo_delay = (
        (ZENODO_REQUEST_DELAY_SECONDS if transport is default_transport else 0.0)
        if zenodo_delay is None
        else zenodo_delay
    )
    all_terms = _dedupe_preserve(norm_decls + norm_queries + norm_consts)
    code_terms = _dedupe_preserve(norm_decls + norm_consts + norm_queries)
    palomar_terms = _dedupe_preserve(norm_decls + norm_queries + norm_consts)
    arxiv_terms = _dedupe_preserve(norm_queries + norm_consts)
    effective_arxiv_terms = arxiv_terms[:1] if live else arxiv_terms

    gh_checks: list[tuple[str, Callable[[], VenueResult]]] = [
        (
            "upstream_prs_issues",
            lambda: _check_github_issues_venue(
                "upstream_prs_issues",
                all_terms,
                repo_scope=upstream_repo,
                excluded_repos=set(),
                excluded_urls=excluded_url_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
                inspect_comments=True,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
        (
            "github_issues",
            lambda: _check_github_issues_venue(
                "github_issues",
                all_terms,
                repo_scope=None,
                excluded_repos=excluded_set | {upstream_repo.lower()},
                excluded_urls=excluded_url_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
        (
            "github_repositories",
            lambda: _check_github_repositories(
                all_terms,
                excluded_repos=source_excluded_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
        (
            "github_code",
            lambda: _check_github_code(
                code_terms,
                excluded_repos=source_excluded_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
    ]

    other_tasks: list[tuple[str, Callable[[], VenueResult]]] = [
        (
            "palomar",
            lambda: _check_palomar(
                palomar_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
        (
            "lefttosolve",
            lambda: _check_lefttosolve(
                norm_decls,
                all_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                deadline=deadline,
            ),
        ),
    ]
    if not skip_erdosproblems:
        other_tasks.append(
            (
                "erdosproblems",
                lambda: _check_erdosproblems(
                    all_terms,
                    token=resolved_token,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )
    if include_arxiv:
        other_tasks.append(
            (
                "arxiv",
                lambda: _check_arxiv(
                    effective_arxiv_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    backoff_dir=backoff_cache_dir,
                    delay_seconds=effective_arxiv_delay,
                    sleep=sleep,
                    deadline=deadline,
                ),
            )
        )
    if include_openalex:
        other_tasks.append(
            (
                "openalex",
                lambda: _check_openalex(
                    arxiv_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    api_key=resolved_openalex_key,
                    cache_dir=active_cache_dir,
                    backoff_dir=backoff_cache_dir,
                    deadline=deadline,
                    max_search_terms=1 if live else None,
                    max_doi_terms=1 if live else None,
                    fetch_citing=not live,
                ),
            )
        )
    if include_hexagon:
        other_tasks.append(
            (
                "hexagon",
                lambda: _check_hexagon(
                    arxiv_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )
    if include_zenodo:
        other_tasks.append(
            (
                "zenodo",
                lambda: _check_zenodo(
                    arxiv_terms,
                    excluded_repos=source_excluded_set,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    delay_seconds=effective_zenodo_delay,
                    sleep=sleep,
                    deadline=deadline,
                ),
            )
        )
    if not skip_isitsolved:
        other_tasks.append(
            (
                "isitsolved",
                lambda: _check_isitsolved(
                    all_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )
    if not skip_qiqcop:
        other_tasks.append(
            (
                "qiqcop",
                lambda: _check_qiqcop(
                    all_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )
    if not skip_airr:
        other_tasks.append(
            (
                "airr",
                lambda: _check_airr(
                    all_terms,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )
    if not skip_live_miners:
        other_tasks.append(
            (
                "live_miners",
                lambda: _check_live_miners(
                    all_terms,
                    excluded_repos=source_excluded_set,
                    token=resolved_token,
                    limit=limit,
                    timeout=timeout,
                    transport=transport,
                    cache_dir=active_cache_dir,
                    deadline=deadline,
                ),
            )
        )

    if transport is default_transport and sleep is time.sleep:
        results_lock = threading.Lock()
        results_by_name: dict[str, VenueResult] = {}

        def _run_gh_sequence() -> None:
            for idx, (v_name, check_fn) in enumerate(gh_checks):
                if deadline is not None and time.monotonic() >= deadline:
                    return
                if idx and github_delay > 0:
                    sleep(github_delay)
                res = _safe_run_venue(v_name, check_fn)
                with results_lock:
                    results_by_name[v_name] = res

        def _run_other(v_name: str, task_fn: Callable[[], VenueResult]) -> None:
            res = _safe_run_venue(v_name, task_fn)
            with results_lock:
                results_by_name[v_name] = res

        runner_tasks: list[Callable[[], None]] = [_run_gh_sequence] + [
            (lambda vn=v_name, fn=task_fn: _run_other(vn, fn)) for v_name, task_fn in other_tasks
        ]
        _run_parallel_bounded(
            runner_tasks,
            max_workers=6,
            deadline=deadline,
            name_prefix="prior-art-venue",
            on_timeout=lambda _idx: None,
            on_error=lambda _idx, _exc: None,
        )
        ordered_names = [name for name, _ in gh_checks] + [name for name, _ in other_tasks]
        with results_lock:
            venues: list[VenueResult] = [
                results_by_name.get(
                    v_name,
                    VenueResult(
                        venue=v_name,
                        status="error",
                        queries_run=(),
                        hits=(),
                        error="wall-clock timeout exceeded",
                    ),
                )
                for v_name in ordered_names
            ]
    else:
        venues = []
        for idx, (v_name, check_fn) in enumerate(gh_checks):
            if idx and github_delay > 0:
                sleep(github_delay)
            venues.append(_safe_run_venue(v_name, check_fn))
        for v_name, task_fn in other_tasks:
            venues.append(_safe_run_venue(v_name, task_fn))

    total_hits = sum(len(v.hits) for v in venues)
    any_incomplete = any(v.status in INCOMPLETE_VENUE_STATUSES for v in venues)
    complete = not any_incomplete
    if total_hits > 0:
        overall = "hits_found"
    elif any_incomplete:
        overall = "incomplete"
    else:
        overall = "none_found"

    timestamp = checked_at or _utc_now_iso()
    return PriorArtReport(
        checked_at=timestamp,
        upstream_repo=upstream_repo,
        queries=tuple(norm_queries),
        declarations=tuple(norm_decls),
        constants=tuple(norm_consts),
        excluded_repos=tuple(norm_excluded),
        excluded_source_repos=tuple(norm_source_excluded),
        excluded_urls=tuple(norm_excluded_urls),
        status=overall,
        complete=complete,
        venues=tuple(venues),
        limit=limit,
    )


def _escape_md_text(text: str, *, escape_pipes: bool = False) -> str:
    cleaned = re.sub(r"[\x00-\x1f\x7f]+", " ", str(text or ""))
    cleaned = " ".join(cleaned.split())
    cleaned = cleaned.replace("<!--", "&lt;!--").replace("-->", "--&gt;")
    cleaned = cleaned.replace("<", "&lt;").replace(">", "&gt;")
    cleaned = cleaned.replace("[", r"\[").replace("]", r"\]")
    if escape_pipes:
        cleaned = cleaned.replace("|", ";")
    return cleaned


def _sanitize_md_url(url: str) -> str:
    cleaned = re.sub(r"[\x00-\x1f\x7f\s]+", "", str(url or ""))
    if not cleaned:
        return ""
    scheme = (urlsplit(cleaned).scheme or "").lower()
    if scheme not in ("http", "https"):
        return ""
    return (
        cleaned.replace("(", "%28")
        .replace(")", "%29")
        .replace("<", "%3C")
        .replace(">", "%3E")
        .replace('"', "%22")
        .replace("'", "%27")
    )


def format_markdown(report: PriorArtReport) -> str:
    complete_str = "true" if report.complete else "false"
    safe_queries = [re.sub(r"[\x00-\x1f\x7f]+", " ", q).replace("-->", "-- >") for q in report.queries]
    safe_decls = [re.sub(r"[\x00-\x1f\x7f]+", " ", d).replace("-->", "-- >") for d in report.declarations]
    safe_consts = [re.sub(r"[\x00-\x1f\x7f]+", " ", c).replace("-->", "-- >") for c in report.constants]
    lines = [
        "## Prior-art check",
        "",
        f"- Checked at (UTC): `{_escape_md_text(report.checked_at)}`",
        f"- Overall status: `{report.status}` (complete=`{complete_str}`; zero hits does not prove novelty; also verify domain databases and re-check before publication)",
        f"- Terms: queries={safe_queries}, declarations={safe_decls}, constants={safe_consts}",
        f"- Results kept per query and venue: `{report.limit}` (a venue can hold more than it shows here)",
    ]
    if report.note:
        lines.append(f"- Note: {_escape_md_text(report.note)}")
    if report.venues:
        lines.extend(
            [
                "",
                "| Venue | Status | Queries | Hits | Notes |",
                "| :--- | :--- | ---: | ---: | :--- |",
            ]
        )
        for v in report.venues:
            note_parts: list[str] = []
            if v.coverage:
                note_parts.append(v.coverage)
            if v.fetched_at:
                note_parts.append(f"fetched={v.fetched_at}")
            if v.error:
                note_parts.append(v.error)
            note = _escape_md_text("; ".join(note_parts), escape_pipes=True)
            lines.append(f"| `{v.venue}` | `{v.status}` | {len(v.queries_run)} | {len(v.hits)} | {note} |")

    all_hits = [h for v in report.venues for h in v.hits]
    if all_hits:
        lines.extend(["", "### Matched external items", ""])
        for h in all_hits:
            date_part = f" ({_escape_md_text(h.date)})" if h.date else ""
            safe_title = _escape_md_text(h.title)
            safe_url = _sanitize_md_url(h.url)
            safe_summary = _escape_md_text(h.summary)
            extra = f" — {safe_summary}" if safe_summary else ""
            if safe_url:
                link_md = f"[{safe_title}]({safe_url})"
            else:
                link_md = safe_title
            lines.append(f"- `{h.venue}`{date_part}: {link_md}{extra}")

    if report.queries or report.declarations or report.constants:
        terms_payload = (
            json.dumps(
                {
                    "queries": list(report.queries),
                    "declarations": list(report.declarations),
                    "constants": list(report.constants),
                },
                ensure_ascii=False,
                separators=(",", ":"),
            )
            .replace("<", "\\u003c")
            .replace(">", "\\u003e")
        )
        lines.extend(["", f"<!-- prior-art-terms: {terms_payload} -->"])
    return "\n".join(lines) + "\n"


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Check external registries and GitHub search for prior work on a scientific problem."
    )
    parser.add_argument("--query", action="append", default=[], help="Search term or problem identifier (repeatable).")
    parser.add_argument("--decl", action="append", default=[], help="Formal declaration name, e.g. OeisA251758.conjecture (repeatable).")
    parser.add_argument("--constant", action="append", default=[], help="Distinctive constant or witness, e.g. 35336848261 (repeatable).")
    parser.add_argument(
        "--terms-from",
        default=None,
        help="Read declared prior-art terms (or unambiguous IDs) from a PR body markdown file.",
    )
    parser.add_argument("--upstream-repo", default=DEFAULT_UPSTREAM_REPO, help=f"Upstream repo for PR/issue lookup (default: {DEFAULT_UPSTREAM_REPO}).")
    parser.add_argument("--exclude-repo", action="append", default=[], help="Repository owner/name to exclude from all GitHub-wide, Zenodo, and live-miner hits (repeatable).")
    parser.add_argument(
        "--exclude-source-repo",
        action="append",
        default=[],
        help="Repository owner/name to exclude from code/repo/Zenodo/live-miner hits while keeping github_issues visible for sibling PRs (repeatable).",
    )
    parser.add_argument(
        "--exclude-url",
        action="append",
        default=[],
        help="Exact PR/issue URL to exclude from GitHub issue/PR hits (repeatable; prevents self-matching).",
    )
    parser.add_argument("--limit", type=int, default=DEFAULT_LIMIT,
                        help=f"Max results to keep per query per venue (default: {DEFAULT_LIMIT}).")
    parser.add_argument("--timeout", type=int, default=20, help="Per-request HTTP timeout in seconds (default: 20).")
    parser.add_argument(
        "--wall-timeout",
        type=int,
        default=None,
        help=f"Total wall-clock timeout in seconds (default: {DEFAULT_WALL_TIMEOUT_SECONDS}, or {LIVE_WALL_TIMEOUT_SECONDS} with --live; 0 disables).",
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="Fast live-registry mode: query real-time registries, GitHub, 1-term OpenAlex, and 1-term arXiv (skipping Zenodo).",
    )
    parser.add_argument("--skip-erdosproblems", action="store_true", help="Skip teorth/erdosproblems registry check.")
    parser.add_argument("--skip-arxiv", action="store_true", help="Skip arXiv API query.")
    parser.add_argument("--skip-openalex", action="store_true", help="Skip OpenAlex Works API query.")
    parser.add_argument("--skip-hexagon", action="store_true", help="Skip Hexagon Math API query.")
    parser.add_argument("--skip-zenodo", action="store_true", help="Skip Zenodo API query.")
    parser.add_argument("--skip-isitsolved", action="store_true", help="Skip isitsolved.com search API query.")
    parser.add_argument("--skip-qiqcop", action="store_true", help="Skip QIQCOP Zoo quantum open-problems API check.")
    parser.add_argument("--skip-airr", action="store_true", help="Skip AIRR.SCIENCE preprint index check.")
    parser.add_argument("--skip-live-miners", action="store_true", help="Skip watched live-miner repository index checks.")
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="Bypass the local cache for all venues.",
    )
    parser.add_argument("--json", action="store_true", help="Print JSON output.")
    parser.add_argument("--markdown", action="store_true", help="Print a Markdown Prior-art check section.")
    parser.add_argument("--fail-on-hits", action="store_true", help="Exit with code 1 when any external hit is found.")
    parser.add_argument(
        "--allow-incomplete",
        action="store_true",
        help="Return exit code 0 even when a venue errored, timed out, or was skipped (default exits 2 on incomplete checks).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit with code 2 if any venue errored, timed out, or was skipped (default behavior; kept for compatibility).",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    queries = list(args.query)
    decls = list(args.decl)
    consts = list(args.constant)

    if args.terms_from:
        try:
            body_text = Path(args.terms_from).read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            sys.stderr.write(f"Could not read --terms-from file {args.terms_from}: {exc}\n")
            return 2
        ext_q, ext_d, ext_c = extract_terms_from_pr_body(body_text)
        queries = _dedupe_preserve(queries + ext_q)
        decls = _dedupe_preserve(decls + ext_d)
        consts = _dedupe_preserve(consts + ext_c)
        if not (queries or decls or consts):
            report = PriorArtReport(
                checked_at=_utc_now_iso(),
                upstream_repo=args.upstream_repo,
                queries=(),
                declarations=(),
                constants=(),
                excluded_repos=tuple(sorted({r.strip().lower() for r in args.exclude_repo if r.strip()})),
                excluded_source_repos=tuple(sorted({r.strip().lower() for r in args.exclude_source_repo if r.strip()})),
                excluded_urls=tuple(sorted({_normalize_url(u) for u in args.exclude_url if u.strip()})),
                status="not_checked",
                complete=False,
                venues=(),
                limit=args.limit,
                note="No searchable terms declared in PR body (paste check_prior_art.py --markdown output or <!-- prior-art-terms: {...} --> to enable automated live checking).",
            )
            if args.json:
                sys.stdout.write(json.dumps(dataclasses.asdict(report), ensure_ascii=False, indent=2) + "\n")
            elif args.markdown:
                sys.stdout.write(format_markdown(report))
            else:
                sys.stdout.write(f"PRIOR-ART STATUS: {report.status} ({report.checked_at}) — {report.note}\n")
            sys.stdout.flush()
            return 0

    if not (queries or decls or consts):
        sys.stderr.write("Pass at least one of --query, --decl, --constant, or --terms-from\n")
        return 2

    report = run_prior_art_check(
        queries=queries,
        declarations=decls,
        constants=consts,
        upstream_repo=args.upstream_repo,
        excluded_repos=args.exclude_repo,
        excluded_source_repos=args.exclude_source_repo,
        excluded_urls=args.exclude_url,
        limit=args.limit,
        timeout=args.timeout,
        wall_timeout=args.wall_timeout,
        live=args.live,
        skip_erdosproblems=args.skip_erdosproblems,
        include_arxiv=not args.skip_arxiv,
        include_openalex=not args.skip_openalex,
        include_hexagon=not args.skip_hexagon,
        include_zenodo=not args.skip_zenodo,
        skip_isitsolved=args.skip_isitsolved,
        skip_qiqcop=args.skip_qiqcop,
        skip_airr=args.skip_airr,
        skip_live_miners=args.skip_live_miners,
        use_cache=False if args.no_cache else None,
    )

    if args.json:
        sys.stdout.write(json.dumps(dataclasses.asdict(report), ensure_ascii=False, indent=2) + "\n")
    elif args.markdown:
        sys.stdout.write(format_markdown(report))
    else:
        sys.stdout.write(
            f"PRIOR-ART STATUS: {report.status} (complete={str(report.complete).lower()}, {report.checked_at})\n"
        )
        for v in report.venues:
            extra_parts = [p for p in (v.coverage, v.error) if p]
            err = f" ({'; '.join(extra_parts)})" if extra_parts else ""
            sys.stdout.write(f"  {v.venue}: {v.status}, hits={len(v.hits)}{err}\n")
            for h in v.hits:
                sys.stdout.write(f"    - {h.title} -> {h.url}\n")

    sys.stdout.flush()
    if args.fail_on_hits and report.status == "hits_found":
        return 1
    if (args.strict or not args.allow_incomplete) and not report.complete:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
