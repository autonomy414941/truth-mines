#!/usr/bin/env python3
"""Check external registries, code search, and literature APIs for prior work on a mathematical problem.

Queries ten public external surfaces (twelve venues) before committing serious effort to a conjecture:
1. Upstream repository PRs, issues, and external proof/paper links in their comments
   (default: google-deepmind/formal-conjectures).
2. GitHub-wide repository, code, and issue/PR search across declarations, terms, and constants.
3. Palomar Registry API (data.palomar-registry.org).
4. lefttosolve2/open-math-agents (exact proofs/<decl>.lean check and status_overrides.json).
5. arXiv API (export.arxiv.org, with DataCite 10.48550 DOI registry fallback on HTTP 403/429).
6. OpenAlex Works API (api.openalex.org) for published non-arXiv mathematics literature.
7. Hexagon Math API (hexagonmath.org/api/v1/works) for AI-assisted and open-math preprints.
8. Zenodo API (zenodo.org/api/records, with DataCite 10.5281 DOI registry fallback on HTTP 403/429/502/503/504).
9. Is It Solved? search API (isitsolved.com/api/search) for real-time claims and status tracking.
10. Watched live AI-math / Lean miner repositories (cached raw markdown indexes).

Zero hits means nothing matched the queried surfaces on the recorded date; it does not
prove a result is new.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import datetime as dt
import hashlib
import html
import json
import os
import posixpath
import re
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Callable, Sequence
from urllib.error import HTTPError, URLError
from urllib.parse import quote, quote_plus
from urllib.request import Request, urlopen

DEFAULT_UPSTREAM_REPO = "google-deepmind/formal-conjectures"
PALOMAR_API_URL = "https://data.palomar-registry.org/api/v1/results"
LEFTTOSOLVE_REPO = "lefttosolve2/open-math-agents"
LEFTTOSOLVE_RAW_BASE = f"https://raw.githubusercontent.com/{LEFTTOSOLVE_REPO}/main"
LEFTTOSOLVE_WEB_BASE = f"https://github.com/{LEFTTOSOLVE_REPO}/blob/main"
LEFTTOSOLVE_GIT_URL = f"https://github.com/{LEFTTOSOLVE_REPO}.git"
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
    ("LeeMarshall1113/ai-math-results", "README.md"),
    ("valenvenk/solved-problems", "README.md"),
    ("lisresearchgroup/math-rsi", "README.md"),
    ("1337isnot1337/solved-conjectures", "CONTENTS.md"),
    ("Argus-AiTeam/argus-mathematics", "open-problems/README.md"),
    ("elder-plinius/V3R1T4S", "TROPHY_CASE.md"),
    ("ProgramComputer/open-math-research", "README.md"),
    ("Aafimalek/novel-discoveries", "README.md"),
)

ALL_VENUES: tuple[str, ...] = (
    "upstream_prs_issues",
    "github_issues",
    "github_repositories",
    "github_code",
    "palomar",
    "lefttosolve",
    "arxiv",
    "openalex",
    "hexagon",
    "zenodo",
    "isitsolved",
    "live_miners",
)

ARXIV_CACHE_TTL_SECONDS = 24 * 60 * 60
ARXIV_REQUEST_DELAY_SECONDS = 3.0
OPENALEX_CACHE_TTL_SECONDS = 24 * 60 * 60
HEXAGON_CACHE_TTL_SECONDS = 24 * 60 * 60
ZENODO_CACHE_TTL_SECONDS = 24 * 60 * 60
ZENODO_REQUEST_DELAY_SECONDS = 2.0
LEFTTOSOLVE_OVERRIDES_CACHE_TTL_SECONDS = 60 * 60
ISITSOLVED_CACHE_TTL_SECONDS = 2 * 60 * 60
LIVE_MINERS_CACHE_TTL_SECONDS = 2 * 60 * 60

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


Transport = Callable[[str, str, dict[str, str], int], HttpResponse]
# Reads one file of lefttosolve2/open-math-agents at a path: (path, want_body, timeout) -> response.
GitReader = Callable[[str, bool, int], HttpResponse]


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
    status: str  # "ok" | "error" | "skipped"
    queries_run: tuple[str, ...]
    hits: tuple[PriorArtHit, ...]
    error: str | None = None


@dataclasses.dataclass(frozen=True)
class PriorArtReport:
    checked_at: str
    upstream_repo: str
    queries: tuple[str, ...]
    declarations: tuple[str, ...]
    constants: tuple[str, ...]
    excluded_repos: tuple[str, ...]
    status: str  # "hits_found" | "none_found" | "incomplete"
    venues: tuple[VenueResult, ...]
    limit: int = DEFAULT_LIMIT


def default_transport(method: str, url: str, headers: dict[str, str], timeout: int) -> HttpResponse:
    req = Request(url, headers=headers, method=method)
    try:
        try:
            response = urlopen(req, timeout=timeout)
        except HTTPError as exc:
            response = exc
        with response as resp:
            if isinstance(resp, HTTPError) or method == "HEAD":
                body = ""
            else:
                body = resp.read().decode("utf-8", errors="replace")
            return HttpResponse(status=int(resp.status), body=body)
    except (URLError, TimeoutError) as exc:
        raise RuntimeError(f"network error ({type(exc).__name__})") from exc


def default_git_reader(path: str, want_body: bool, timeout: int) -> HttpResponse:
    """Read a file of the lefttosolve registry through git, which GitHub serves when it refuses
    the raw and API addresses of that repository. Status 200 or 404 as for HTTP; 599 on failure."""
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0"}
    with tempfile.TemporaryDirectory(prefix="prior-art-git-") as tmp:

        def git(*args: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                ["git", "-C", tmp, *args], capture_output=True, text=True, timeout=timeout * 3, env=env
            )

        try:
            steps = (
                git("init", "-q"),
                git("remote", "add", "origin", LEFTTOSOLVE_GIT_URL),
                git("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", "main"),
            )
            if any(step.returncode != 0 for step in steps):
                return HttpResponse(599, "")
            listed = git("ls-tree", "FETCH_HEAD", "--", path)
            if listed.returncode != 0:
                return HttpResponse(599, "")
            if not listed.stdout.strip():
                return HttpResponse(404, "")
            if not want_body:
                return HttpResponse(200, "")
            blob = git("cat-file", "-p", f"FETCH_HEAD:{path}")
            return HttpResponse(200, blob.stdout) if blob.returncode == 0 else HttpResponse(599, "")
        except (OSError, subprocess.TimeoutExpired):
            return HttpResponse(599, "")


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
        m = re.match(r"https?://github\.com/([^/]+/[^/]+)(?:/|$)", cleaned, re.IGNORECASE)
        if m:
            if m.group(1).lower() == own_repo:
                continue
        seen.add(cleaned)
        links.append(cleaned)
    return links


def _check_github_issues_venue(
    venue: str,
    terms: list[str],
    *,
    repo_scope: str | None,
    excluded_repos: set[str],
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
    inspect_comments: bool = False,
) -> VenueResult:
    if not terms:
        return VenueResult(venue=venue, status="skipped", queries_run=(), hits=())
    headers = _github_headers(token)
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    inspected_threads: set[tuple[str, int]] = set()
    errors: list[str] = []

    for term in terms:
        q = f'repo:{repo_scope} "{term}"' if repo_scope else f'"{term}"'
        queries_run.append(q)
        url = f"{GITHUB_API_BASE}/search/issues?q={quote_plus(q)}&per_page={limit}"
        try:
            resp = transport("GET", url, headers, timeout)
        except RuntimeError as exc:
            errors.append(str(exc))
            continue
        if resp.status != 200:
            errors.append(_format_http_error(resp.status, q))
            continue
        data = json.loads(resp.body)
        for item in data.get("items", []):
            html_url = str(item.get("html_url") or "")
            item_repo = _extract_repo_from_github_url(html_url)
            if item_repo and item_repo in excluded_repos:
                continue
            kind = "PR" if "pull_request" in item else "issue"
            state = str(item.get("state") or "")
            comments = int(item.get("comments") or 0)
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
            if inspect_comments and comments > 0 and repo_label and isinstance(number, int):
                thread_key = (repo_label.lower(), number)
                if thread_key in inspected_threads:
                    continue
                inspected_threads.add(thread_key)
                comment_per_page = min(30, max(limit, 10))
                comment_url = (
                    f"{GITHUB_API_BASE}/repos/{repo_label}/issues/{number}/comments"
                    f"?per_page={comment_per_page}"
                )
                try:
                    c_resp = transport("GET", comment_url, headers, timeout)
                except RuntimeError as exc:
                    errors.append(str(exc))
                    continue
                if c_resp.status != 200:
                    errors.append(_format_http_error(c_resp.status, f"{repo_label}#{number} comments"))
                    continue
                comment_items = json.loads(c_resp.body)
                if not isinstance(comment_items, list):
                    continue
                for comment in comment_items:
                    if not isinstance(comment, dict):
                        continue
                    ext_links = _extract_external_comment_links(str(comment.get("body") or ""), repo_label)
                    if not ext_links:
                        continue
                    c_url = str(comment.get("html_url") or "")
                    if not c_url or c_url in hits_by_url:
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

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue=venue,
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue=venue, status="ok", queries_run=tuple(queries_run), hits=hits)


def _check_github_repositories(
    terms: list[str],
    *,
    excluded_repos: set[str],
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
) -> VenueResult:
    venue = "github_repositories"
    if not terms:
        return VenueResult(venue=venue, status="skipped", queries_run=(), hits=())
    headers = _github_headers(token)
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []

    for term in terms:
        q = f'"{term}" in:name,description,readme is:public'
        queries_run.append(q)
        url = f"{GITHUB_API_BASE}/search/repositories?q={quote_plus(q)}&per_page={limit}"
        try:
            resp = transport("GET", url, headers, timeout)
        except RuntimeError as exc:
            errors.append(str(exc))
            continue
        if resp.status != 200:
            errors.append(_format_http_error(resp.status, q))
            continue
        data = json.loads(resp.body)
        if data.get("incomplete_results"):
            errors.append(f"GitHub returned incomplete search results for {q}")
        for item in data.get("items", []):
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

    return VenueResult(
        venue=venue,
        status="error" if errors else "ok",
        queries_run=tuple(queries_run),
        hits=tuple(hits_by_url.values()),
        error="; ".join(errors) if errors else None,
    )


def _check_github_code(
    terms: list[str],
    *,
    excluded_repos: set[str],
    token: str | None,
    limit: int,
    timeout: int,
    transport: Transport,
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

    for term in terms:
        q = f'"{term}"'
        queries_run.append(q)
        url = f"{GITHUB_API_BASE}/search/code?q={quote_plus(q)}&per_page={limit}"
        try:
            resp = transport("GET", url, headers, timeout)
        except RuntimeError as exc:
            errors.append(str(exc))
            continue
        if resp.status != 200:
            errors.append(_format_http_error(resp.status, q))
            continue
        data = json.loads(resp.body)
        total = int(data.get("total_count") or 0)
        for item in data.get("items", []):
            repo_full = str((item.get("repository") or {}).get("full_name") or "")
            if repo_full.lower() in excluded_repos:
                continue
            html_url = str(item.get("html_url") or "")
            if html_url in hits_by_url:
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
    if errors:
        return VenueResult(
            venue="github_code",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="github_code", status="ok", queries_run=tuple(queries_run), hits=hits)


def _check_palomar(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="palomar", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_id: dict[str, PriorArtHit] = {}
    errors: list[str] = []

    for term in terms:
        queries_run.append(term)
        url = f"{PALOMAR_API_URL}?q={quote_plus(term)}"
        try:
            resp = transport("GET", url, headers, timeout)
        except RuntimeError as exc:
            errors.append(str(exc))
            continue
        if resp.status != 200:
            errors.append(_format_http_error(resp.status, term))
            continue
        data = json.loads(resp.body)
        for entry in data.get("entries", [])[:limit]:
            entry_id = str(entry.get("id") or "")
            if not entry_id or entry_id in hits_by_id:
                continue
            repo = str((entry.get("source") or {}).get("repository") or "")
            entry_url = (
                f"https://github.com/{repo}"
                if repo
                else f"https://data.palomar-registry.org/{entry.get('path', '')}"
            )
            title = str(entry.get("title") or entry_id)
            published = str(entry.get("published_at") or "")[:10] or None
            thms = (entry.get("formalization") or {}).get("theorem_names") or []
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
    if errors:
        return VenueResult(
            venue="palomar",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="palomar", status="ok", queries_run=tuple(queries_run), hits=hits)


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


def _cache_read(cache_dir: Path | None, bucket: str, key: str, ttl_seconds: int) -> str | None:
    if cache_dir is None or ttl_seconds <= 0:
        return None
    path = _cache_path(cache_dir, bucket, key)
    try:
        st = path.stat()
        if time.time() - st.st_mtime > ttl_seconds:
            return None
        return path.read_text(encoding="utf-8")
    except OSError:
        return None


def _cache_write(cache_dir: Path | None, bucket: str, key: str, body: str) -> None:
    if cache_dir is None:
        return
    path = _cache_path(cache_dir, bucket, key)
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}.{threading.get_ident()}.tmp")
        tmp.write_text(body, encoding="utf-8")
        os.replace(tmp, path)
    except OSError:
        pass


_PROCESS_BACKOFF_SECONDS = 300.0
_BACKOFF_LOCK = threading.Lock()
_PROCESS_BACKOFF_UNTIL: dict[str, float] = {}


def _is_process_backed_off(key: str) -> bool:
    now = time.monotonic()
    with _BACKOFF_LOCK:
        return now < _PROCESS_BACKOFF_UNTIL.get(key, 0.0)


def _set_process_backoff(key: str, seconds: float = _PROCESS_BACKOFF_SECONDS) -> None:
    until = time.monotonic() + max(0.0, seconds)
    with _BACKOFF_LOCK:
        if until > _PROCESS_BACKOFF_UNTIL.get(key, 0.0):
            _PROCESS_BACKOFF_UNTIL[key] = until


def _reset_process_backoffs() -> None:
    with _BACKOFF_LOCK:
        _PROCESS_BACKOFF_UNTIL.clear()


def _resolve_openalex_api_key(explicit_key: str | None) -> str | None:
    if explicit_key is not None:
        return explicit_key.strip() or None
    env_key = os.environ.get("OPENALEX_API_KEY", "").strip()
    return env_key or None


def _check_lefttosolve(
    declarations: list[str],
    all_terms: list[str],
    *,
    token: str | None = None,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    git_reader: GitReader | None = None,
) -> VenueResult:
    if not declarations and not all_terms:
        return VenueResult(venue="lefttosolve", status="skipped", queries_run=(), hits=())
    headers = {"User-Agent": "truth-mines-prior-art-checker"}
    gh_headers = _github_headers(token)
    gh_raw_headers = {**gh_headers, "Accept": "application/vnd.github.raw+json"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []

    for decl in declarations:
        quoted_decl = quote(decl, safe="._-")
        raw_url = f"{LEFTTOSOLVE_RAW_BASE}/proofs/{quoted_decl}.lean"
        queries_run.append(f"proofs/{decl}.lean")
        try:
            resp = transport("HEAD", raw_url, headers, timeout)
        except RuntimeError as exc:
            errors.append(str(exc))
            continue
        if resp.status in (403, 429):
            api_url = (
                f"{GITHUB_API_BASE}/repos/{LEFTTOSOLVE_REPO}/contents/"
                f"proofs/{quoted_decl}.lean?ref=main"
            )
            try:
                resp = transport("GET", api_url, gh_headers, timeout)
            except RuntimeError as exc:
                errors.append(str(exc))
                continue
        if resp.status in (403, 429) and git_reader is not None:
            resp = git_reader(f"proofs/{decl}.lean", False, timeout)
        if resp.status == 200:
            web_url = f"{LEFTTOSOLVE_WEB_BASE}/proofs/{quoted_decl}.lean"
            hits_by_url[web_url] = PriorArtHit(
                venue="lefttosolve",
                query=f"proofs/{decl}.lean",
                title=f"{LEFTTOSOLVE_REPO}: proofs/{decl}.lean",
                url=web_url,
                summary="exact proof file present",
            )
        elif resp.status != 404:
            errors.append(_format_http_error(resp.status, f"proofs/{decl}.lean"))

    if all_terms:
        overrides_url = f"{LEFTTOSOLVE_RAW_BASE}/data/status_overrides.json"
        queries_run.append("data/status_overrides.json")
        cached_body = _cache_read(
            cache_dir,
            "lefttosolve",
            "data/status_overrides.json",
            LEFTTOSOLVE_OVERRIDES_CACHE_TTL_SECONDS,
        )
        overrides_body: str | None = cached_body
        if overrides_body is None:
            try:
                resp = transport("GET", overrides_url, headers, timeout)
            except RuntimeError as exc:
                errors.append(str(exc))
            else:
                if resp.status in (403, 429):
                    api_url = (
                        f"{GITHUB_API_BASE}/repos/{LEFTTOSOLVE_REPO}/contents/"
                        "data/status_overrides.json?ref=main"
                    )
                    try:
                        resp = transport("GET", api_url, gh_raw_headers, timeout)
                    except RuntimeError as exc:
                        errors.append(str(exc))
                        resp = None
                if resp is not None and resp.status in (403, 429) and git_reader is not None:
                    resp = git_reader("data/status_overrides.json", True, timeout)
                if resp is not None:
                    if resp.status != 200:
                        errors.append(_format_http_error(resp.status, "status_overrides.json"))
                    else:
                        overrides_body = resp.body
                        _cache_write(cache_dir, "lefttosolve", "data/status_overrides.json", overrides_body)

        if overrides_body is not None:
            data = json.loads(overrides_body)
            for entry in data.get("entries", []):
                haystack = "\n".join(
                    [
                        str(entry.get("id") or ""),
                        str(entry.get("title") or ""),
                        str(entry.get("summary") or ""),
                        " ".join(str(s) for s in (entry.get("sources") or [])),
                    ]
                )
                matched_term = next(
                    (t for t in all_terms if _matches_override_term(t, haystack)),
                    None,
                )
                if not matched_term:
                    continue
                sources = entry.get("sources") or []
                hit_url = str(sources[0]) if sources else f"{LEFTTOSOLVE_WEB_BASE}/data/status_overrides.json"
                if hit_url in hits_by_url:
                    continue
                hits_by_url[hit_url] = PriorArtHit(
                    venue="lefttosolve",
                    query=matched_term,
                    title=f"[{entry.get('status', '')}] {entry.get('title', entry.get('id', ''))}",
                    url=hit_url,
                    date=str(entry.get("date") or "") or None,
                    summary=str(entry.get("summary") or "")[:180],
                )

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue="lefttosolve",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="lefttosolve", status="ok", queries_run=tuple(queries_run), hits=hits)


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


def _check_arxiv(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    delay_seconds: float = ARXIV_REQUEST_DELAY_SECONDS,
    sleep: Callable[[float], None] = time.sleep,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="arxiv", status="skipped", queries_run=(), hits=())
    arxiv_headers = {"User-Agent": "truth-mines-prior-art-checker"}
    datacite_headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    made_arxiv_request = False
    use_process_backoff = transport is default_transport
    arxiv_blocked = use_process_backoff and _is_process_backed_off("arxiv")

    for term in terms:
        search_q = f'all:"{term}"'
        queries_run.append(search_q)
        cache_key = f"{limit}:{search_q}"

        term_hits = _read_cached_hits(
            cache_dir, "arxiv", "arxiv", ARXIV_CACHE_TTL_SECONDS, cache_key, search_q
        )
        if term_hits is None:
            arxiv_block_status: int | None = None
            if not arxiv_blocked and use_process_backoff and _is_process_backed_off("arxiv"):
                arxiv_blocked = True
            if not arxiv_blocked:
                if made_arxiv_request and delay_seconds > 0:
                    sleep(delay_seconds)
                made_arxiv_request = True
                url = (
                    f"{ARXIV_API_URL}?search_query={quote_plus(search_q)}"
                    f"&max_results={limit}&sortBy=submittedDate&sortOrder=descending"
                )
                try:
                    resp = transport("GET", url, arxiv_headers, timeout)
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
                        _set_process_backoff("arxiv")
                else:
                    errors.append(_format_http_error(resp.status, search_q))
                    continue

            if term_hits is None:
                dc_query = _datacite_query(term)
                dc_url = (
                    f"{DATACITE_API_URL}?prefix={ARXIV_DOI_PREFIX}"
                    f"&query={quote_plus(dc_query)}&page%5Bsize%5D={limit}&sort=-created"
                )
                error_prefix = f"arXiv HTTP {arxiv_block_status}; " if arxiv_block_status is not None else ""
                try:
                    dc_resp = transport("GET", dc_url, datacite_headers, timeout)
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

        for hit in term_hits:
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue="arxiv",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="arxiv", status="ok", queries_run=tuple(queries_run), hits=hits)


def _check_openalex(
    terms: list[str],
    *,
    limit: int,
    timeout: int,
    transport: Transport,
    api_key: str | None = None,
    cache_dir: Path | None = None,
) -> VenueResult:
    if not terms:
        return VenueResult(venue="openalex", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []
    use_process_backoff = transport is default_transport
    backoff_key = "openalex:keyed" if api_key else "openalex:anon"

    for term in terms:
        search_q = f'"{term}"' if " " in term else term
        queries_run.append(search_q)
        cache_key = f"{limit}:{search_q}"
        body = _cache_read(cache_dir, "openalex", cache_key, OPENALEX_CACHE_TTL_SECONDS)
        if body is None:
            if use_process_backoff and _is_process_backed_off(backoff_key):
                errors.append(f"HTTP 429 for {search_q} (backoff)")
                continue
            url = (
                f"{OPENALEX_API_URL}?search={quote_plus(search_q)}&per-page={limit}"
                "&select=id,doi,display_name,publication_date,authorships,primary_location"
            )
            if api_key:
                url += f"&api_key={quote_plus(api_key)}"
            try:
                resp = transport("GET", url, headers, timeout)
            except RuntimeError as exc:
                errors.append(str(exc))
                continue
            if resp.status != 200:
                if resp.status == 429 and use_process_backoff:
                    _set_process_backoff(backoff_key)
                errors.append(_format_http_error(resp.status, search_q))
                continue
            body = resp.body
            _cache_write(cache_dir, "openalex", cache_key, body)
        data = json.loads(body)
        for work in data.get("results", [])[:limit]:
            if not isinstance(work, dict):
                continue
            primary = work.get("primary_location") or {}
            work_url = str(work.get("doi") or primary.get("landing_page_url") or work.get("id") or "").strip()
            if not work_url or work_url in hits_by_url:
                continue
            title = " ".join(str(work.get("display_name") or work.get("id") or "").split())
            published = str(work.get("publication_date") or "")[:10] or None
            authors = [
                str((a.get("author") or {}).get("display_name") or "").strip()
                for a in (work.get("authorships") or [])[:3]
                if isinstance(a, dict)
            ]
            venue_name = str(((primary.get("source") or {}).get("display_name")) or "").strip()
            parts = [", ".join(a for a in authors if a)]
            if venue_name:
                parts.append(venue_name)
            summary = " · ".join(p for p in parts if p)
            hits_by_url[work_url] = PriorArtHit(
                venue="openalex",
                query=search_q,
                title=title,
                url=work_url,
                date=published,
                summary=summary,
            )

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue="openalex",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="openalex", status="ok", queries_run=tuple(queries_run), hits=hits)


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

    for search_term in search_terms:
        queries_run.append(search_term)
        cache_key = f"{limit}:{search_term}"
        data: dict[str, object] | None = None
        cached_body = _cache_read(cache_dir, "hexagon", cache_key, HEXAGON_CACHE_TTL_SECONDS)
        if cached_body is not None:
            try:
                parsed = json.loads(cached_body)
                if isinstance(parsed, dict):
                    data = parsed
            except json.JSONDecodeError:
                data = None

        if data is None:
            url = f"{HEXAGON_API_URL}?q={quote_plus(search_term)}&limit={limit}"
            try:
                resp = transport("GET", url, headers, timeout)
            except RuntimeError as exc:
                errors.append(str(exc))
                continue
            if resp.status != 200:
                errors.append(_format_http_error(resp.status, search_term))
                continue
            try:
                parsed = json.loads(resp.body)
                if not isinstance(parsed, dict):
                    raise ValueError("Hexagon response must be a JSON object")
            except (json.JSONDecodeError, ValueError) as exc:
                errors.append(f"JSON parse error for {search_term}: {exc}")
                continue
            data = parsed
            _cache_write(cache_dir, "hexagon", cache_key, resp.body)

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
    if errors:
        return VenueResult(
            venue="hexagon",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="hexagon", status="ok", queries_run=tuple(queries_run), hits=hits)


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
    made_zenodo_request = False
    use_process_backoff = transport is default_transport
    block_reason: str | None = (
        "Zenodo backoff" if (use_process_backoff and _is_process_backed_off("zenodo")) else None
    )

    def request_index(url: str) -> HttpResponse | None:
        nonlocal block_reason
        try:
            response = transport("GET", url, headers, timeout)
        except RuntimeError as exc:
            block_reason = f"Zenodo {exc}"
            return None
        if response.status in (403, 429, 502, 503, 504):
            block_reason = f"Zenodo HTTP {response.status}"
            if use_process_backoff:
                _set_process_backoff("zenodo")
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
                dc_query = _datacite_query(term)
                dc_url = (
                    f"{DATACITE_API_URL}?prefix={ZENODO_DOI_PREFIX}"
                    f"&query={quote_plus(dc_query)}&page%5Bsize%5D={fetch_size}&sort=-created"
                )
                error_prefix = f"{block_reason}; " if block_reason else ""
                try:
                    dc_resp = transport("GET", dc_url, headers, timeout)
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

        for hit in term_hits:
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue="zenodo",
            status="error",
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
_MD_LINK_RE = re.compile(r"(?<!!)\[([^\]]+)\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
_MD_IMAGE_RE = re.compile(r"!\[[^\]]*\]\([^)]*\)")
_HTML_ANCHOR_HREF_RE = re.compile(r"<a\b[^>]*\bhref=[\"']([^\"']+)[\"']", re.IGNORECASE)
_HTML_STRONG_RE = re.compile(r"<strong\b[^>]*>(.*?)</strong>", re.IGNORECASE | re.DOTALL)
_HTML_TAG_RE = re.compile(r"<[^>]+>")
_HTML_TD_BLOCK_RE = re.compile(r"<td\b[^>]*>.*?</td>", re.IGNORECASE | re.DOTALL)
_MD_TABLE_SEP_RE = re.compile(r"^\|?(?:\s*:?-+:?\s*\|)+\s*:?-+:?\s*\|?$")
_MD_LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+")
_ASSET_EXTENSIONS = (".png", ".svg", ".jpg", ".jpeg", ".gif", ".webp", ".ico")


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


def _parse_isitsolved_results(body: str, term: str, limit: int) -> list[PriorArtHit]:
    data = json.loads(body)
    if not isinstance(data, dict):
        raise ValueError("isitsolved response must be a JSON object")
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
) -> VenueResult:
    if not terms:
        return VenueResult(venue="isitsolved", status="skipped", queries_run=(), hits=())
    headers = {"Accept": "application/json", "User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    hits_by_url: dict[str, PriorArtHit] = {}
    errors: list[str] = []

    for term in terms:
        queries_run.append(term)
        cache_key = f"{limit}:{term}"
        term_hits = _read_cached_hits(
            cache_dir, "isitsolved", "isitsolved", ISITSOLVED_CACHE_TTL_SECONDS, cache_key, term
        )
        if term_hits is None:
            url = f"{ISITSOLVED_API_URL}?q={quote_plus(term)}"
            try:
                resp = transport("GET", url, headers, timeout)
            except RuntimeError as exc:
                errors.append(str(exc))
                continue
            if resp.status != 200:
                errors.append(_format_http_error(resp.status, term))
                continue
            try:
                term_hits = _parse_isitsolved_results(resp.body, term, limit)
            except (json.JSONDecodeError, ValueError) as exc:
                errors.append(f"JSON parse error for {term}: {type(exc).__name__}")
                continue
            _write_cached_hits(cache_dir, "isitsolved", cache_key, "isitsolved", term_hits)

        for hit in term_hits:
            if hit.url not in hits_by_url:
                hits_by_url[hit.url] = hit

    hits = tuple(hits_by_url.values())
    if errors:
        return VenueResult(
            venue="isitsolved",
            status="error",
            queries_run=tuple(queries_run),
            hits=hits,
            error="; ".join(errors),
        )
    return VenueResult(venue="isitsolved", status="ok", queries_run=tuple(queries_run), hits=hits)


def _clean_markdown_fragment(raw: str) -> str:
    text = _MD_IMAGE_RE.sub(" ", raw)
    text = _HTML_TAG_RE.sub(" ", text)
    text = html.unescape(text)
    text = _MD_LINK_RE.sub(r"\1", text)
    text = re.sub(r"^\s*#+\s*", "", text)
    text = _MD_LIST_ITEM_RE.sub("", text)
    text = text.replace("**", "").replace("__", "").replace("`", "")
    text = re.sub(r"(?<!\w)\*|\*(?!\w)", "", text)
    text = text.strip().strip("|")
    return " ".join(text.split())


def _is_asset_href(href: str) -> bool:
    clean = href.split("#", 1)[0].split("?", 1)[0].lower()
    return clean.endswith(_ASSET_EXTENSIONS)


def _resolve_repo_relative_url(repo: str, index_path: str, href: str) -> str | None:
    suffix = ""
    path_part = href
    for sep in ("#", "?"):
        if sep in path_part:
            idx = path_part.index(sep)
            suffix = path_part[idx:] + suffix
            path_part = path_part[:idx]
    path_part = path_part.strip()
    if not path_part:
        return None
    base_dir = posixpath.dirname(index_path)
    joined = posixpath.normpath(posixpath.join(base_dir, path_part) if base_dir else path_part)
    joined = joined.lstrip("/")
    if not joined or joined == "." or joined.startswith(".."):
        return None
    last_seg = posixpath.basename(joined)
    kind = "blob" if "." in last_seg else "tree"
    return f"https://github.com/{repo}/{kind}/main/{quote(joined, safe='/._-~')}{suffix}"


def _extract_markdown_entry_url(raw_entry: str, repo: str, index_path: str) -> str:
    fallback = f"https://github.com/{repo}/blob/main/{quote(index_path.lstrip('/'), safe='/._-~')}"
    candidates: list[tuple[int, str]] = []
    for match in _MD_LINK_RE.finditer(raw_entry):
        candidates.append((match.start(), match.group(2).strip()))
    for match in _HTML_ANCHOR_HREF_RE.finditer(raw_entry):
        candidates.append((match.start(), html.unescape(match.group(1)).strip()))
    candidates.sort(key=lambda pair: pair[0])

    own_repo_prefix = f"https://github.com/{repo.lower()}/"
    for _, href in candidates:
        if not href or href.startswith(("#", "mailto:", "javascript:")) or _is_asset_href(href):
            continue
        if href.startswith(("http://", "https://")):
            if href.lower().startswith(own_repo_prefix):
                return href
            continue
        resolved = _resolve_repo_relative_url(repo, index_path, href)
        if resolved:
            return resolved
    return fallback


def _extract_miner_entry_title(raw_entry: str, clean_text: str) -> str:
    strong = _HTML_STRONG_RE.search(raw_entry)
    if strong:
        strong_clean = _clean_markdown_fragment(strong.group(1))
        if strong_clean:
            return strong_clean.replace("[", "(").replace("]", ")")[:140]

    stripped = raw_entry.lstrip()
    if stripped.startswith("|"):
        raw_cells = [cell.strip() for cell in stripped.strip("|").split("|")]
        cells: list[str] = []
        for raw_cell in raw_cells:
            cleaned_cell = _clean_markdown_fragment(raw_cell)
            if not cleaned_cell or cleaned_cell in ("—", "-", "–"):
                continue
            if not cells and re.fullmatch(r"\d+", cleaned_cell):
                continue
            cells.append(cleaned_cell)
        if len(cells) >= 2 and " " not in cells[0] and len(cells[0]) <= 60:
            title = f"{cells[0]}: {cells[1]}"
        elif cells:
            title = cells[0]
        else:
            title = clean_text
        return title.replace("|", "·").replace("[", "(").replace("]", ")")[:140]

    return clean_text.replace("|", "·").replace("[", "(").replace("]", ")")[:140]


def _split_markdown_entries(markdown_text: str) -> list[str]:
    lines = markdown_text.splitlines()
    blocks: list[str] = []
    para_buf: list[str] = []
    list_buf: list[str] = []
    td_buf: list[str] | None = None
    in_fence = False
    fence_marker = ""

    def flush_buffers() -> None:
        if para_buf:
            blocks.append(" ".join(para_buf))
            para_buf.clear()
        if list_buf:
            blocks.append(" ".join(list_buf))
            list_buf.clear()

    idx = 0
    total = len(lines)
    while idx < total:
        line = lines[idx]
        stripped = line.strip()

        if in_fence:
            if stripped.startswith(fence_marker):
                in_fence = False
                fence_marker = ""
            idx += 1
            continue

        if stripped.startswith(("```", "~~~")):
            flush_buffers()
            in_fence = True
            fence_marker = stripped[:3]
            idx += 1
            continue

        if td_buf is not None:
            td_buf.append(line)
            if "</td>" in stripped.lower():
                blocks.append("\n".join(td_buf))
                td_buf = None
            idx += 1
            continue

        lower_stripped = stripped.lower()
        if "<td" in lower_stripped:
            flush_buffers()
            matches = _HTML_TD_BLOCK_RE.findall(line)
            if matches:
                blocks.extend(matches)
            else:
                td_buf = [line]
            idx += 1
            continue

        if re.fullmatch(r"</?(?:table|thead|tbody|tr|th|p|div|picture|br)\b[^>]*>", lower_stripped):
            flush_buffers()
            idx += 1
            continue

        if not stripped:
            flush_buffers()
            idx += 1
            continue

        if stripped.startswith("|"):
            flush_buffers()
            if _MD_TABLE_SEP_RE.match(stripped):
                idx += 1
                continue
            if idx + 1 < total and _MD_TABLE_SEP_RE.match(lines[idx + 1].strip()):
                idx += 2
                continue
            blocks.append(stripped)
            idx += 1
            continue

        if stripped.startswith("#"):
            flush_buffers()
            blocks.append(stripped)
            idx += 1
            continue

        if _MD_LIST_ITEM_RE.match(line):
            flush_buffers()
            list_buf.append(stripped)
            idx += 1
            continue

        if list_buf:
            list_buf.append(stripped)
        else:
            para_buf.append(stripped)
        idx += 1

    flush_buffers()
    if td_buf:
        blocks.append("\n".join(td_buf))
    return blocks


def _parse_miner_index(markdown_text: str, repo: str, index_path: str) -> list[_MinerIndexEntry]:
    entries: list[_MinerIndexEntry] = []
    for raw_block in _split_markdown_entries(markdown_text):
        clean_text = _clean_markdown_fragment(raw_block)
        if not clean_text:
            continue
        url = _extract_markdown_entry_url(raw_block, repo, index_path)
        title = _extract_miner_entry_title(raw_block, clean_text)
        summary = clean_text.replace("|", "·")[:240]
        folded = _fold_match_text(clean_text)
        entries.append(
            _MinerIndexEntry(
                repo=repo,
                title=f"{repo}: {title}",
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
    limit: int,
    timeout: int,
    transport: Transport,
    cache_dir: Path | None = None,
    watched_repos: Sequence[tuple[str, str]] = WATCHED_MINER_REPOS,
) -> VenueResult:
    active_repos = [
        (repo.strip(), path.strip().lstrip("/"))
        for repo, path in watched_repos
        if repo.strip() and path.strip() and repo.strip().lower() not in excluded_repos
    ]
    if not terms or not active_repos:
        return VenueResult(venue="live_miners", status="skipped", queries_run=(), hits=())

    headers = {"User-Agent": "truth-mines-prior-art-checker"}
    queries_run: list[str] = []
    parsed_entries: list[_MinerIndexEntry] = []
    errors: list[str] = []
    fetched_ok = 0

    for repo, index_path in active_repos:
        repo_label = f"{repo}/{index_path}"
        queries_run.append(repo_label)
        cache_key = f"{repo}/main/{index_path}"
        body = _cache_read(cache_dir, "live_miners_index", cache_key, LIVE_MINERS_CACHE_TTL_SECONDS)
        if body is None:
            raw_url = f"https://raw.githubusercontent.com/{repo}/main/{quote(index_path, safe='/._-~')}"
            try:
                resp = transport("GET", raw_url, headers, timeout)
            except RuntimeError as exc:
                errors.append(f"{repo_label}: {exc}")
                continue
            if resp.status != 200:
                errors.append(_format_http_error(resp.status, repo_label))
                continue
            body = resp.body
            _cache_write(cache_dir, "live_miners_index", cache_key, body)
        fetched_ok += 1
        parsed_entries.extend(_parse_miner_index(body, repo, index_path))

    if fetched_ok == 0:
        return VenueResult(
            venue="live_miners",
            status="error",
            queries_run=tuple(queries_run),
            hits=(),
            error="; ".join(errors) or "all watched miner repositories failed",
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
    return VenueResult(
        venue="live_miners",
        status="ok",
        queries_run=tuple(queries_run),
        hits=tuple(hits_by_key.values()),
        error=error_note,
    )


def run_prior_art_check(
    *,
    queries: list[str] | None = None,
    declarations: list[str] | None = None,
    constants: list[str] | None = None,
    upstream_repo: str = DEFAULT_UPSTREAM_REPO,
    excluded_repos: list[str] | None = None,
    token: str | None = None,
    openalex_api_key: str | None = None,
    limit: int = DEFAULT_LIMIT,
    timeout: int = 20,
    include_arxiv: bool = True,
    include_openalex: bool = True,
    include_hexagon: bool = True,
    include_zenodo: bool = True,
    include_isitsolved: bool = True,
    include_live_miners: bool = True,
    skip_isitsolved: bool = False,
    skip_live_miners: bool = False,
    use_cache: bool | None = None,
    cache_dir: Path | None = None,
    arxiv_delay: float | None = None,
    zenodo_delay: float | None = None,
    github_delay: float = 0.0,
    sleep: Callable[[float], None] = time.sleep,
    transport: Transport = default_transport,
    git_reader: GitReader | None = None,
    checked_at: str | None = None,
) -> PriorArtReport:
    norm_queries = _dedupe_preserve(queries or [])
    norm_decls = _dedupe_preserve(declarations or [])
    norm_consts = _dedupe_preserve(constants or [])
    norm_excluded = sorted({r.strip().lower() for r in (excluded_repos or []) if r.strip()})
    excluded_set = set(norm_excluded)

    resolved_token = _resolve_github_token(token)
    resolved_openalex_key = _resolve_openalex_api_key(openalex_api_key)
    cache_enabled = (transport is default_transport) if use_cache is None else use_cache
    active_cache_dir = (cache_dir or _default_cache_dir()) if cache_enabled else None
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
    if git_reader is None and transport is default_transport:
        git_reader = default_git_reader
    all_terms = _dedupe_preserve(norm_decls + norm_queries + norm_consts)
    code_terms = _dedupe_preserve(norm_decls + norm_consts + norm_queries)
    palomar_terms = _dedupe_preserve(norm_decls + norm_queries + norm_consts)
    arxiv_terms = _dedupe_preserve(norm_queries + norm_consts)

    def _run_github_venues() -> list[VenueResult]:
        checks: list[Callable[[], VenueResult]] = [
            lambda: _check_github_issues_venue(
                "upstream_prs_issues",
                all_terms,
                repo_scope=upstream_repo,
                excluded_repos=set(),
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
                inspect_comments=True,
            ),
            lambda: _check_github_issues_venue(
                "github_issues",
                all_terms,
                repo_scope=None,
                excluded_repos=excluded_set | {upstream_repo.lower()},
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
            ),
            lambda: _check_github_repositories(
                all_terms,
                excluded_repos=excluded_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
            ),
            lambda: _check_github_code(
                code_terms,
                excluded_repos=excluded_set,
                token=resolved_token,
                limit=limit,
                timeout=timeout,
                transport=transport,
            ),
        ]
        results: list[VenueResult] = []
        for idx, check in enumerate(checks):
            if idx and github_delay > 0:
                sleep(github_delay)
            results.append(check())
        return results

    other_tasks: list[Callable[[], VenueResult]] = [
        lambda: _check_palomar(
            palomar_terms,
            limit=limit,
            timeout=timeout,
            transport=transport,
        ),
        lambda: _check_lefttosolve(
            norm_decls,
            all_terms,
            token=resolved_token,
            timeout=timeout,
            transport=transport,
            cache_dir=active_cache_dir,
            git_reader=git_reader,
        ),
    ]
    if include_arxiv:
        other_tasks.append(
            lambda: _check_arxiv(
                arxiv_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                delay_seconds=effective_arxiv_delay,
                sleep=sleep,
            )
        )
    if include_openalex:
        other_tasks.append(
            lambda: _check_openalex(
                arxiv_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                api_key=resolved_openalex_key,
                cache_dir=active_cache_dir,
            )
        )
    if include_hexagon:
        other_tasks.append(
            lambda: _check_hexagon(
                arxiv_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
            )
        )
    if include_zenodo:
        other_tasks.append(
            lambda: _check_zenodo(
                arxiv_terms,
                excluded_repos=excluded_set,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
                delay_seconds=effective_zenodo_delay,
                sleep=sleep,
            )
        )
    if include_isitsolved and not skip_isitsolved:
        other_tasks.append(
            lambda: _check_isitsolved(
                all_terms,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
            )
        )
    if include_live_miners and not skip_live_miners:
        other_tasks.append(
            lambda: _check_live_miners(
                all_terms,
                excluded_repos=excluded_set,
                limit=limit,
                timeout=timeout,
                transport=transport,
                cache_dir=active_cache_dir,
            )
        )

    if transport is default_transport and sleep is time.sleep:
        # Keep the four GitHub API venues sequential on one worker to respect GitHub Search rate limits,
        # while running independent external venues concurrently.
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            gh_future = pool.submit(_run_github_venues)
            other_futures = [pool.submit(task) for task in other_tasks]
            venues: list[VenueResult] = list(gh_future.result())
            venues.extend(fut.result() for fut in other_futures)
    else:
        venues = _run_github_venues()
        venues.extend(task() for task in other_tasks)

    total_hits = sum(len(v.hits) for v in venues)
    any_incomplete = any(v.status != "ok" for v in venues)
    if total_hits > 0:
        overall = "hits_found"
    elif any_incomplete:
        overall = "incomplete"
    else:
        overall = "none_found"

    timestamp = checked_at or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return PriorArtReport(
        checked_at=timestamp,
        upstream_repo=upstream_repo,
        queries=tuple(norm_queries),
        declarations=tuple(norm_decls),
        constants=tuple(norm_consts),
        excluded_repos=tuple(norm_excluded),
        status=overall,
        venues=tuple(venues),
        limit=limit,
    )


def format_markdown(report: PriorArtReport) -> str:
    lines = [
        "## Prior-art check",
        "",
        f"- Checked at (UTC): `{report.checked_at}`",
        f"- Overall status: `{report.status}` (zero hits does not prove novelty; also verify domain databases and re-check before publication)",
        f"- Terms: queries={list(report.queries)}, declarations={list(report.declarations)}, constants={list(report.constants)}",
        f"- Results kept per query and venue: `{report.limit}` (a venue can hold more than it shows here)",
        "",
        "| Venue | Status | Queries | Hits | Notes |",
        "| :--- | :--- | ---: | ---: | :--- |",
    ]
    for v in report.venues:
        note = v.error or ""
        lines.append(f"| `{v.venue}` | `{v.status}` | {len(v.queries_run)} | {len(v.hits)} | {note} |")

    all_hits = [h for v in report.venues for h in v.hits]
    if all_hits:
        lines.extend(["", "### Matched external items", ""])
        for h in all_hits:
            date_part = f" ({h.date})" if h.date else ""
            extra = f" — {h.summary}" if h.summary else ""
            lines.append(f"- `{h.venue}`{date_part}: [{h.title}]({h.url}){extra}")
    return "\n".join(lines) + "\n"


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Check external registries and GitHub search for prior work on a conjecture."
    )
    parser.add_argument("--query", action="append", default=[], help="Search term or problem identifier (repeatable).")
    parser.add_argument("--decl", action="append", default=[], help="Formal declaration name, e.g. OeisA251758.conjecture (repeatable).")
    parser.add_argument("--constant", action="append", default=[], help="Distinctive constant or witness, e.g. 35336848261 (repeatable).")
    parser.add_argument("--upstream-repo", default=DEFAULT_UPSTREAM_REPO, help=f"Upstream repo for PR/issue lookup (default: {DEFAULT_UPSTREAM_REPO}).")
    parser.add_argument("--exclude-repo", action="append", default=[], help="Repository owner/name to exclude from GitHub-wide and Zenodo hits (repeatable).")
    parser.add_argument("--limit", type=int, default=DEFAULT_LIMIT,
                        help=f"Max results to keep per query per venue (default: {DEFAULT_LIMIT}).")
    parser.add_argument("--timeout", type=int, default=20, help="Per-request HTTP timeout in seconds (default: 20).")
    parser.add_argument("--skip-arxiv", action="store_true", help="Skip arXiv API query.")
    parser.add_argument("--skip-openalex", action="store_true", help="Skip OpenAlex Works API query.")
    parser.add_argument("--skip-hexagon", action="store_true", help="Skip Hexagon Math API query.")
    parser.add_argument("--skip-zenodo", action="store_true", help="Skip Zenodo API query.")
    parser.add_argument("--skip-isitsolved", action="store_true", help="Skip isitsolved.com search API query.")
    parser.add_argument("--skip-live-miners", action="store_true", help="Skip watched live-miner repository index checks.")
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="Bypass the local cache for arXiv, OpenAlex, Hexagon, Zenodo, lefttosolve, isitsolved, and live_miners.",
    )
    parser.add_argument("--json", action="store_true", help="Print JSON output.")
    parser.add_argument("--markdown", action="store_true", help="Print a Markdown Prior-art check section.")
    parser.add_argument("--fail-on-hits", action="store_true", help="Exit with code 1 when any external hit is found.")
    parser.add_argument(
        "--allow-incomplete",
        action="store_true",
        help="Return exit code 0 even when a venue errored or was skipped (default exits 2 on incomplete checks).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit with code 2 if any venue errored or was skipped (default behavior; kept for compatibility).",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if not (args.query or args.decl or args.constant):
        sys.stderr.write("Pass at least one of --query, --decl, or --constant\n")
        return 2

    report = run_prior_art_check(
        queries=args.query,
        declarations=args.decl,
        constants=args.constant,
        upstream_repo=args.upstream_repo,
        excluded_repos=args.exclude_repo,
        limit=args.limit,
        timeout=args.timeout,
        include_arxiv=not args.skip_arxiv,
        include_openalex=not args.skip_openalex,
        include_hexagon=not args.skip_hexagon,
        include_zenodo=not args.skip_zenodo,
        skip_isitsolved=args.skip_isitsolved,
        skip_live_miners=args.skip_live_miners,
        use_cache=False if args.no_cache else None,
    )

    if args.json:
        sys.stdout.write(json.dumps(dataclasses.asdict(report), ensure_ascii=False, indent=2) + "\n")
    elif args.markdown:
        sys.stdout.write(format_markdown(report))
    else:
        sys.stdout.write(
            f"PRIOR-ART STATUS: {report.status} ({report.checked_at})\n"
        )
        for v in report.venues:
            err = f" ({v.error})" if v.error else ""
            sys.stdout.write(f"  {v.venue}: {v.status}, hits={len(v.hits)}{err}\n")
            for h in v.hits:
                sys.stdout.write(f"    - {h.title} -> {h.url}\n")

    if args.fail_on_hits and report.status == "hits_found":
        return 1
    if (args.strict or not args.allow_incomplete) and any(v.status != "ok" for v in report.venues):
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
