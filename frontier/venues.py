"""Resilient external venue fetchers, local TTL caching, and canonical math field registry."""
from __future__ import annotations

import base64
import collections
import concurrent.futures
import dataclasses
import datetime
from email.utils import parsedate_to_datetime
import gzip
import hashlib
import html
from html.parser import HTMLParser
import json
import os
import posixpath
import re
import subprocess
import threading
import time
import unicodedata
from pathlib import Path
from typing import Any, Callable, Literal, Mapping, Sequence
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

VenueStatus = Literal["ok", "fallback_ok", "rate_limited", "error"]


@dataclasses.dataclass(frozen=True)
class VenueFetchResult:
    status: VenueStatus
    backend: str
    items: list[dict[str, Any]]
    error: str = ""
    fetched_at: str = ""
    covered_until: str = ""
    complete: bool = True


@dataclasses.dataclass(frozen=True)
class HttpResponse:
    status: int
    body: str
    headers: Mapping[str, str] = dataclasses.field(default_factory=dict)


HttpCallable = Callable[[str, Mapping[str, str], int], str | HttpResponse]

# Canonical table of all 30 non-math.GM, non-math.HO arXiv math.* subject categories.
ALL_MATH_ARXIV_CATEGORIES: dict[str, str] = {
    "math.AC": "Commutative Algebra",
    "math.AG": "Algebraic Geometry",
    "math.AP": "Analysis of PDEs",
    "math.AT": "Algebraic Topology",
    "math.CA": "Classical Analysis and ODEs",
    "math.CO": "Combinatorics",
    "math.CT": "Category Theory",
    "math.CV": "Complex Variables",
    "math.DG": "Differential Geometry",
    "math.DS": "Dynamical Systems",
    "math.FA": "Functional Analysis",
    "math.GN": "General Topology",
    "math.GR": "Group Theory",
    "math.GT": "Geometric Topology",
    "math.IT": "Information Theory",
    "math.KT": "K-Theory and Homology",
    "math.LO": "Logic",
    "math.MG": "Metric Geometry",
    "math.MP": "Mathematical Physics",
    "math.NA": "Numerical Analysis",
    "math.NT": "Number Theory",
    "math.OA": "Operator Algebras",
    "math.OC": "Optimization and Control",
    "math.PR": "Probability",
    "math.QA": "Quantum Algebra",
    "math.RA": "Rings and Algebras",
    "math.RT": "Representation Theory",
    "math.SG": "Symplectic Geometry",
    "math.SP": "Spectral Theory",
    "math.ST": "Statistics Theory",
}

_ARXIV_MATH_LOWER_TO_CANONICAL: dict[str, str] = {
    code.lower(): code for code in ALL_MATH_ARXIV_CATEGORIES
}
_ARXIV_MATH_ALIASES: dict[str, str] = {
    "math-ph": "math.MP",
    "cs.it": "math.IT",
    "stat.th": "math.ST",
}

USER_AGENT = "truth-mines-frontier-map/2.0"
TRUTH_MINES_ZENODO_CONCEPT_ID = "24754230"
TRUTH_MINES_REPO_SLUG = "tomato414941/truth-mines"
CROSSREF_USER_AGENT = (
    f"{USER_AGENT} (https://github.com/{TRUTH_MINES_REPO_SLUG}; mailto:truth-mines@users.noreply.github.com)"
)
DEFAULT_VENUE_CACHE_DIR = Path.home() / ".cache" / "truth-mines" / "frontier-map-venues"
CACHE_TTL_2H = 2 * 60 * 60
CACHE_TTL_24H = 24 * 60 * 60
CACHE_TTL_7D = 7 * 24 * 60 * 60

ISITSOLVED_STATUS_URL = "https://isitsolved.com/status.md"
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

ARXIV_OAI_URL = "https://export.arxiv.org/oai2"
ARXIV_API_URL = "https://export.arxiv.org/api/query"
DATACITE_API_URL = "https://api.datacite.org/dois"
ARXIV_DOI_PREFIX = "10.48550"
OPENALEX_WORKS_URL = "https://api.openalex.org/works"
CROSSREF_WORKS_URL = "https://api.crossref.org/works"
ZENODO_RECORDS_URL = "https://zenodo.org/api/records"
HEXAGON_WORKS_URL = "https://hexagonmath.org/api/v1/works"
PALOMAR_RESULTS_URL = "https://data.palomar-registry.org/api/v1/results"
AIMPL_BASE_URL = "http://aimpl.org/"
STACKEXCHANGE_QUESTIONS_URL = "https://api.stackexchange.com/2.3/questions"
KOUROVKA_DOI = "10.48550/arxiv.1401.0300"
ERDOS_PROBLEMS_RAW_URL = "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"
ERDOS_PROBLEMS_GH_PATH = "repos/teorth/erdosproblems/contents/data/problems.yaml"
GITHUB_SEARCH_REPOS_URL = "https://api.github.com/search/repositories"
GITHUB_SEARCH_REPOS_GH_PATH = "search/repositories"
GITHUB_REPO_DRIFT_WINDOW_DAYS = 30
DEFAULT_GITHUB_REPO_DRIFT_QUERIES: tuple[str, ...] = (
    "topic:lean4",
    "conjecture lean4 in:name,description,readme",
    "proof mathlib in:name,description",
    "language:Lean counterexample OR disproof OR refutation in:name,description",
    'language:Lean "open problem" OR "open problems" in:name,description',
    "user:ObuchiYuki language:Lean",
    "user:mathdiscoveries language:Lean",
)

ARXIV_COLLECTION = "arXiv recent open problems"
ARXIV_SOURCE_REGISTRY = "arxiv.org"
AIMPL_COLLECTION = "AIM Problem Lists"
AIMPL_SOURCE_REGISTRY = "aimpl.org"
HEXAGON_COLLECTION = "HexagonMath recent open problems"
HEXAGON_SOURCE_REGISTRY = "hexagonmath.org"
LIVE_MO_COLLECTION = "MathOverflow (live open)"
LIVE_MO_SOURCE_REGISTRY = "mathoverflow.net"

ARXIV_WINDOW_DAYS = 45
ARXIV_MAX_ENTRIES = 400
ARXIV_MAX_OAI_PAGES = 8
ARXIV_OAI_PAUSE = 3.0
ZENODO_REQUEST_PAUSE = 2.5  # <= 24 requests/minute (Zenodo unauthenticated cap is ~60/min)

_OAI_NS = {
    "oai": "http://www.openarchives.org/OAI/2.0/",
    "arxiv": "http://arxiv.org/OAI/arXiv/",
}
_ATOM_NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "arxiv": "http://arxiv.org/schemas/atom",
}

ARXIV_OPEN_PROBLEM_RE = re.compile(
    r"\b(conjectures?|open problems?|open questions?|we ask whether|it remains open)\b",
    re.I,
)
_ARXIV_CONJ_NP = (
    r"(?:(?!\b(?:that|if|whether|when|where|assuming|under|motivated|inspired|related|toward|towards|conditional|modulo)\b)"
    r"[^\s.!?;:,()]+[\s,]+){0,10}?"
)
_ARXIV_TARGET_NOUN = r"(?:conjectures?(?:~?\d+|~?[A-Z]\b)?|open\s+(?:problems?|questions?))"
_ARXIV_SOLVE_BASE = r"(?:prove|reprove|disprove|resolve|settle|refute|confirm|establish|verify|solve|answer|falsify|validate|violate|deduce)"
_ARXIV_SOLVE_3SG = r"(?:proves|reproves|disproves|resolves|settles|refutes|confirms|establishes|verifies|solves|answers|falsifies|validates|violates|deduces)"
_ARXIV_SOLVE_ING = r"(?:proving|reproving|disproving|resolving|settling|refuting|confirming|establishing|verifying|solving|answering|falsifying|validating|violating|deducing)"
ARXIV_SOLVED_OR_SURVEY_TITLE_RE = re.compile(
    r"\b(?:disproof|refutation|counterexamples?)\s+(?:of|to)\b"
    r"|^\s*(?:a\s+|an\s+|on\s+(?:a|the)\s+)?(?:[a-z0-9-]+\s+){0,3}(?:proof|resolution|solution)\s+(?:of|to)\b"
    r"|\b(?:proof|resolution|solution)\s+(?:of|to)\b.*\b(?:conjectures?|problems?|questions?|hypothes(?:is|es))\b"
    r"|\bfailure\s+of\b.*\b(?:conjectures?|hypothes(?:is|es))\b"
    r"|\b(?:conjectures?|problems?|questions?|hypothes(?:is|es))\b.*\b(?:is|are)\s+(?:true|false)\s*[.?!]?\s*$"
    r"|\bsurvey\b",
    re.I,
)
ARXIV_SOLVED_OR_SURVEY_ABSTRACT_RE = re.compile(
    rf"\b(?:"
    rf"(?:we\s+(?:(?:also|further|here|first|then|explicitly|completely|fully|partially)\s+)?{_ARXIV_SOLVE_BASE}"
    rf"|and\s+(?:also\s+|further\s+|completely\s+|fully\s+)?{_ARXIV_SOLVE_BASE}"
    rf"|(?<!\bthat\s){_ARXIV_SOLVE_3SG}"
    rf"|(?<!\btoward\s)(?<!\btowards\s){_ARXIV_SOLVE_ING}"
    rf"|(?<!\bto\s)(?<!\bnot\s)(?<!\bwould\s)(?<!\bcould\s)(?<!\bmay\s)(?<!\bmight\s)(?<!\bcan\s)"
    rf"(?:disprove|refute|settle|resolve|falsify|violate))\s+{_ARXIV_CONJ_NP}{_ARXIV_TARGET_NOUN}"
    rf"|(?<!['’]s\s)(?<!\brecent\s)(?<!\bcelebrated\s)"
    rf"(?:counterexamples?|proof|disproof|resolution|solution|refutation|verification|(?:affirmative|negative)\s+answers?)"
    rf"\s+(?:of|to)\s+{_ARXIV_CONJ_NP}{_ARXIV_TARGET_NOUN}"
    rf"|(?:we\s+(?:also\s+|first\s+|then\s+)?(?:show|prove|demonstrate)\s+that\s+|(?:so|hence|thus)\s+|in\s+other\s+words,\s+|main\s+result[^.!?;]{{0,40}}\bis\s+that\s+)"
    rf"{_ARXIV_CONJ_NP}conjectures?\s+{_ARXIV_CONJ_NP}(?:is\s+(?:true|false)|are\s+(?:true|false)|holds?|fails?|does\s+not\s+hold)"
    rf"|(?:was|remained|has\s+been)\s+(?:left\s+as\s+)?an?\s+open\s+(?:problem|question)"
    rf"|in\s+this\s+survey|this\s+(?:is\s+a\s+|paper\s+is\s+a\s+)?survey"
    rf"|the\s+survey\s+(?:features|presents|reviews|covers|discusses|gives|provides|summarizes)"
    rf")\b",
    re.I,
)
ARXIV_STILL_OPEN_RE = re.compile(
    r"\b(?:"
    r"we\s+(?:also\s+|further\s+)?ask\s+(?:whether|if)"
    r"|we\s+(?:also\s+|further\s+)?conjecture\b"
    r"|and\s+conjecture\s+(?:that|a\b|an\b|the\b)"
    r"|lead(?:s|ing)?\s+us\s+to\s+conjecture\b"
    r"|(?:leads?\s+to|motivate[sd]?)\s+(?:a\s+|an\s+|several\s+|some\s+)?(?:[a-z0-9-]+\s+){0,3}conjectures?"
    r"|(?:formulate|pose|propose|raise|introduce|state|put\s+forward)\s+"
    r"(?:as\s+a\s+conjecture|(?:and\s+[^.!?;]{1,40}\s+)?"
    r"(?:a\s+|an\s+|several\s+|some\s+|two\s+|three\s+|various\s+|the\s+following\s+)?"
    r"(?:(?:new|further|related|natural|open|strengthened|generalized|modified|revised)\s+)*"
    r"(?:conjectures?|open\s+(?:problems?|questions?)))"
    r"|(?:new|the\s+following)\s+(?:conjectures?|open\s+(?:problems?|questions?))"
    r"|remains?\s+open"
    r"|open\s+(?:problems?|questions?)\s+(?:are\s+(?:raised|presented|posed|discussed|formulated|suggested|stated|listed)|remain)"
    r"|(?:present|raise|pose|list|discuss|include|end\s+with|conclude\s+with)\s+"
    r"(?:a\s+|an\s+|some\s+|several\s+|numerous\s+|many\s+|further\s+)?open\s+(?:problems?|questions?)"
    r")\b",
    re.I,
)

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_ARXIV_ID_RE = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.|arxiv:)(\d{4}\.\d{4,5}|[a-z-]+(?:\.[a-z-]+)?/\d{7})(?:v\d+)?(?:\.pdf)?",
    re.I,
)
_URL_RE = re.compile(r"https?://[^\s<>\"'\)\]]+")
_QUERY_TOKEN_RE = re.compile(r'"([^"]+)"|(\S+)')
_ARXIV_SPECIAL_RE = re.compile(r"[():,'/+*-]")
_ARXIV_PREFIX_RE = re.compile(r"^(?:all|ti|au|abs|co|jr|cat|rn|id):", re.I)
_STOPWORDS = frozenset(
    {
        "the", "and", "for", "with", "from", "into", "that", "this", "over", "under",
        "problem", "problems", "conjecture", "conjectures", "number", "numbers",
        "on", "of", "in", "to", "by", "or", "an", "as", "is", "at", "be",
    }
)
_TITLE_STOPWORDS = _STOPWORDS | frozenset(
    {
        "theorem", "theorems", "bound", "bounds", "graph", "graphs",
        "small", "open", "lower", "upper", "proof", "proofs", "sets", "versus",
    }
)
_TITLE_DASH_RE = re.compile(r"[\u2010-\u2015\u2212]|--+")
_FOLD_CHAR_MAP = str.maketrans(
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
_ASCII_TO_DIACRITIC_NAMES: dict[str, str] = {
    "polya": "p\u00f3lya",
    "erdos": "erd\u0151s",
    "cerny": "\u010dern\u00fd",
    "toth": "t\u00f3th",
    "lovasz": "lov\u00e1sz",
    "krzyz": "krzy\u017c",
    "haggkvist": "h\u00e4ggkvist",
    "broue": "brou\u00e9",
    "mobius": "m\u00f6bius",
    "turan": "tur\u00e1n",
    "szemeredi": "szemer\u00e9di",
    "bollobas": "bollob\u00e1s",
    "kroger": "kr\u00f6ger",
    "laba": "\u0142aba",
    "grunbaum": "gr\u00fcnbaum",
    "furedi": "f\u00fcredi",
    "sarkozy": "s\u00e1rk\u00f6zy",
    "szego": "szeg\u0151",
}
_ASCII_DIACRITIC_RE = re.compile(
    r"\b(" + "|".join(sorted(_ASCII_TO_DIACRITIC_NAMES, key=len, reverse=True)) + r")(?='s\b|\b)",
    re.I,
)
OPENALEX_RATE_LIMIT_BACKOFF_SECONDS = 300.0
OPENALEX_REQUEST_PAUSE_SECONDS = 0.1
CROSSREF_REQUEST_PAUSE_SECONDS = 1.05
CROSSREF_RATE_LIMIT_BACKOFF_SECONDS = 2.0
CROSSREF_MAX_RETRY_AFTER_SECONDS = 60.0
HEXAGON_SEARCH_MAX_BYTES = 45
_OPENALEX_BACKOFF_UNTIL = 0.0
_CROSSREF_BACKOFF_UNTIL = 0.0
_SELF_ZENODO_DOI_RE = re.compile(
    rf"(?:10\.5281/zenodo\.|zenodo\.org/records?/){re.escape(TRUTH_MINES_ZENODO_CONCEPT_ID)}(?![0-9])",
    re.I,
)
_SELF_REPO_SLUG_RE = re.compile(
    rf"{re.escape(TRUTH_MINES_REPO_SLUG)}(?:/|\.git\b|[?#]|$)",
    re.I,
)
_GENERIC_MO_TAGS = frozenset(
    {"open-problems", "open-problem", "conjectures", "conjecture", "reference-request", "big-list", "soft-question"}
)
_DEFAULT_CACHE = object()
_LAST_ZENODO_TS = 0.0


def _clean_text(value: object) -> str:
    return re.sub(r"\s+", " ", str(value or "")).strip()


def _utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def normalize_arxiv_math_category(raw: object) -> str:
    """Normalize an arXiv category token to one of the 30 canonical math.* codes, or ''."""
    token = _clean_text(raw).lower()
    if not token:
        return ""
    if token in _ARXIV_MATH_LOWER_TO_CANONICAL:
        return _ARXIV_MATH_LOWER_TO_CANONICAL[token]
    return _ARXIV_MATH_ALIASES.get(token, "")


def normalize_arxiv_id(raw: object) -> str:
    """Strip arXiv URL/DOI/prefix and version suffix (vN), returning the canonical ID."""
    text = _clean_text(raw)
    if not text:
        return ""
    match = _ARXIV_ID_RE.search(text)
    if match:
        return match.group(1).lower()
    text = re.sub(r"^https?://arxiv\.org/(?:abs|pdf)/", "", text, flags=re.I)
    text = re.sub(r"^10\.48550/arxiv\.", "", text, flags=re.I)
    text = re.sub(r"^arxiv:", "", text, flags=re.I)
    text = re.sub(r"\.pdf$", "", text, flags=re.I)
    text = re.sub(r"v\d+$", "", text, flags=re.I).strip()
    return text.lower()


def arxiv_poses_open_problem(title: str, summary: str) -> bool:
    """Return True when an arXiv abstract poses an open problem or conjecture without being a solution/survey."""
    if not ARXIV_OPEN_PROBLEM_RE.search(summary):
        return False
    if ARXIV_SOLVED_OR_SURVEY_TITLE_RE.search(title):
        return False
    if ARXIV_SOLVED_OR_SURVEY_ABSTRACT_RE.search(summary) and not ARXIV_STILL_OPEN_RE.search(summary):
        return False
    return True


def _valid_iso_date_prefix(raw: object) -> str:
    candidate = str(raw or "").strip()[:10]
    if not _ISO_DATE_RE.match(candidate):
        return ""
    try:
        datetime.date.fromisoformat(candidate)
    except ValueError:
        return ""
    return candidate


def _resolve_cache_dir(cache_dir: Path | None | object, http_get: HttpCallable | None) -> Path | None:
    if cache_dir is _DEFAULT_CACHE:
        return DEFAULT_VENUE_CACHE_DIR if http_get is None else None
    return Path(cache_dir) if cache_dir is not None else None


def _cache_path(cache_dir: Path, namespace: str, key: str) -> Path:
    digest = hashlib.sha256(key.encode("utf-8")).hexdigest()[:32]
    return cache_dir / namespace / f"{digest}.json"


def read_venue_cache(
    cache_dir: Path | None,
    namespace: str,
    key: str,
    ttl_seconds: int,
    *,
    now_ts: float | None = None,
) -> Any | None:
    """Read a cached JSON payload if it exists and is younger than ttl_seconds."""
    if cache_dir is None or ttl_seconds <= 0:
        return None
    path = _cache_path(cache_dir, namespace, key)
    if not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return None
        fetched_at = float(data.get("fetched_at") or 0.0)
        current = time.time() if now_ts is None else now_ts
        if current - fetched_at > ttl_seconds:
            return None
        payload = data.get("payload")
        if isinstance(payload, dict):
            payload = dict(payload)
            fetched_at = float(data.get("fetched_at") or 0.0)
            if fetched_at:
                payload.setdefault("_fetched_at", datetime.datetime.fromtimestamp(fetched_at, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        return payload
    except Exception:
        return None


def write_venue_cache(
    cache_dir: Path | None,
    namespace: str,
    key: str,
    payload: Any,
    *,
    now_ts: float | None = None,
) -> None:
    """Atomically write a JSON payload to the local venue cache."""
    if cache_dir is None:
        return
    path = _cache_path(cache_dir, namespace, key)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}.{threading.get_ident()}"
    wrapped = {
        "fetched_at": time.time() if now_ts is None else now_ts,
        "payload": payload,
    }
    try:
        tmp.write_text(json.dumps(wrapped, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink()


def default_http_request(url: str, headers: Mapping[str, str], timeout: int = 20) -> HttpResponse:
    """Perform an HTTP GET with gzip decoding and typed status reporting."""
    req = urllib.request.Request(url, headers=dict(headers))
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read()
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            if resp_headers.get("content-encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            return HttpResponse(
                status=int(resp.status),
                body=raw.decode("utf-8", errors="replace"),
                headers=resp_headers,
            )
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in (exc.headers.items() if exc.headers else ())}
        body = ""
        try:
            raw = exc.read()
            if raw:
                if resp_headers.get("content-encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
                    raw = gzip.decompress(raw)
                body = raw.decode("utf-8", errors="replace")
        except Exception:
            body = ""
        return HttpResponse(status=int(exc.code), body=body, headers=resp_headers)
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise RuntimeError(f"network error ({type(exc).__name__}): {exc}") from exc


def _call_http(
    http_get: HttpCallable | None,
    url: str,
    headers: Mapping[str, str],
    timeout: int = 20,
) -> HttpResponse:
    fn = http_get if http_get is not None else default_http_request
    try:
        result = fn(url, headers, timeout)
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in (exc.headers.items() if exc.headers else ())}
        return HttpResponse(status=int(exc.code), body="", headers=resp_headers)
    if isinstance(result, HttpResponse):
        return result
    return HttpResponse(status=200, body=str(result), headers={})


def _status_for_http(code: int) -> VenueStatus:
    return "rate_limited" if code == 429 else "error"


def _extract_query_parts(query: str) -> tuple[list[str], list[str]]:
    phrases: list[str] = []
    tokens: list[str] = []
    for m in _QUERY_TOKEN_RE.finditer(_clean_text(query)):
        quoted, bare = m.group(1), m.group(2)
        if quoted:
            cleaned = _clean_text(quoted).lower()
            if cleaned:
                phrases.append(cleaned)
        elif bare:
            cleaned = bare.strip(".,;:!?").lower()
            if not cleaned or cleaned in ("and", "or", "not", "andnot"):
                continue
            if cleaned in _STOPWORDS:
                continue
            if len(cleaned) >= 3 or any(ch.isdigit() for ch in cleaned):
                tokens.append(cleaned)
    return phrases, tokens


def _fold_title_text(text: str) -> str:
    translated = _clean_text(text).translate(_FOLD_CHAR_MAP)
    nfkd = unicodedata.normalize("NFKD", translated)
    stripped = "".join(ch for ch in nfkd if not unicodedata.combining(ch))
    return _TITLE_DASH_RE.sub("-", stripped).lower()


@dataclasses.dataclass(frozen=True)
class _LocalQuery:
    phrases: tuple[str, ...]
    tokens: tuple[str, ...]
    phrase_words: tuple[tuple[str, ...], ...]
    text_token_minimum: int

    def matches_text(self, text: str) -> bool:
        if not text or any(phrase and phrase not in text for phrase in self.phrases):
            return False
        return sum(1 for token in self.tokens if token and token in text) >= self.text_token_minimum

    def title_anchors(self) -> tuple[str, ...]:
        """Return substrings of which at least one must occur in a matching title."""
        if self.phrases:
            return tuple(max(words, key=len, default=phrase) for phrase, words in zip(self.phrases, self.phrase_words))
        required = min(2, len(self.tokens))
        tokens = sorted((token for token in self.tokens if token), key=len, reverse=True)
        return tuple(tokens[:len(tokens) - required + 1]) if len(tokens) >= required else ()

    def matches_title(self, title: str) -> bool:
        if not title:
            return False
        if self.phrases:
            return any(
                (phrase and phrase in title) or (words and all(word in title for word in words))
                for phrase, words in zip(self.phrases, self.phrase_words)
            )
        return sum(1 for token in self.tokens if token and token in title) >= min(2, len(self.tokens))


def _compile_local_query(query: str) -> _LocalQuery:
    phrases, tokens = _extract_query_parts(query)
    folded_phrases = tuple(_fold_title_text(phrase) for phrase in phrases)
    folded_tokens = tuple(_fold_title_text(token) for token in tokens)
    phrase_words = tuple(tuple(_significant_phrase_words(phrase)) for phrase in folded_phrases)
    if not phrases and not tokens:
        raw = _fold_title_text(_clean_text(query).strip('"'))
        if not raw:
            return _LocalQuery((), ("",), (), 1)
        folded_phrases = (raw,)
        phrase_words = ((),)
    count = sum(bool(token) for token in folded_tokens)
    minimum = count if count <= 2 else (2 * count + 2) // 3
    return _LocalQuery(folded_phrases, folded_tokens, phrase_words, minimum)


def query_matches_text(query: str, *texts: object) -> bool:
    """Return True when quoted phrases and significant query tokens appear in the given texts."""
    haystack = _fold_title_text(" ".join(_clean_text(t) for t in texts if t))
    compiled = _compile_local_query(query)
    return compiled.matches_text(haystack)


def _significant_phrase_words(phrase: str) -> list[str]:
    words: list[str] = []
    for raw in phrase.split():
        word = raw.strip(".,;:!?\"'")
        if word.endswith("'s") or word.endswith("\u2019s"):
            word = word[:-2]
        word = word.strip(".,;:!?\"'")
        if not word or word in _TITLE_STOPWORDS:
            continue
        if len(word) >= 4 or any(ch.isdigit() for ch in word):
            words.append(word)
    return words


def query_matches_title(query: str, title: str) -> bool:
    """Return True when a search query shows direct topical relevance in a work title."""
    return _compile_local_query(query).matches_title(_fold_title_text(title))


def _format_arxiv_atom_query(phrase: str) -> str:
    parts: list[str] = []
    for m in _QUERY_TOKEN_RE.finditer(_clean_text(phrase)):
        tok = f'"{m.group(1)}"' if m.group(1) is not None else m.group(2)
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


def _expand_diacritic_variant(text: str) -> str | None:
    def _repl(match: re.Match[str]) -> str:
        return _ASCII_TO_DIACRITIC_NAMES[match.group(1).lower()]

    expanded, count = _ASCII_DIACRITIC_RE.subn(_repl, text)
    return expanded if count > 0 and expanded != text else None


def _format_datacite_phrase_query(query: str) -> str:
    cleaned = _clean_text(query)
    phrases, tokens = _extract_query_parts(cleaned)
    terms: list[str] = []
    for p in phrases:
        clean_p = p.replace('"', "")
        alt_p = _expand_diacritic_variant(clean_p)
        if alt_p:
            terms.append(f'("{clean_p}" OR "{alt_p}")')
        else:
            terms.append(f'"{clean_p}"')
    for tok in tokens:
        escaped = tok.replace("\\", "\\\\").replace('"', '\\"')
        base_tok = f'"{escaped}"' if _ARXIV_SPECIAL_RE.search(tok) else escaped
        alt_tok = _expand_diacritic_variant(tok)
        if alt_tok:
            alt_esc = alt_tok.replace("\\", "\\\\").replace('"', '\\"')
            alt_fmt = f'"{alt_esc}"' if _ARXIV_SPECIAL_RE.search(alt_tok) else alt_esc
            terms.append(f"({base_tok} OR {alt_fmt})")
        else:
            terms.append(base_tok)
    if not terms:
        escaped = cleaned.strip('"').replace("\\", "\\\\").replace('"', '\\"')
        if not escaped:
            return ""
        alt = _expand_diacritic_variant(escaped)
        return f'("{escaped}" OR "{alt}")' if alt else f'"{escaped}"'
    return " AND ".join(terms)


def _datacite_date(attrs: Mapping[str, Any]) -> str:
    dates = attrs.get("dates")
    if isinstance(dates, list):
        submitted: list[str] = []
        for entry in dates:
            if isinstance(entry, Mapping) and entry.get("dateType") == "Submitted":
                d = _valid_iso_date_prefix(entry.get("date"))
                if d:
                    submitted.append(d)
        if submitted:
            return max(submitted)
    for key in ("created", "registered", "updated", "published"):
        d = _valid_iso_date_prefix(attrs.get(key))
        if d:
            return d
    return ""


def _datacite_title(attrs: Mapping[str, Any]) -> str:
    titles = attrs.get("titles")
    if isinstance(titles, list):
        for item in titles:
            if isinstance(item, Mapping):
                t = _clean_text(item.get("title"))
                if t:
                    return t
    return ""


def _datacite_abstract(attrs: Mapping[str, Any]) -> str:
    descs = attrs.get("descriptions")
    if isinstance(descs, list):
        fallback = ""
        for item in descs:
            if not isinstance(item, Mapping):
                continue
            text = _clean_text(item.get("description"))
            if not text:
                continue
            if str(item.get("descriptionType") or "").lower() == "abstract":
                return text
            if not fallback:
                fallback = text
        return fallback
    return ""


def _datacite_primary_category(attrs: Mapping[str, Any], default_category: str = "") -> str:
    subjects = attrs.get("subjects")
    if isinstance(subjects, list):
        for item in subjects:
            raw = item.get("subject") if isinstance(item, Mapping) else item
            norm = normalize_arxiv_math_category(raw)
            if norm:
                return norm
    return normalize_arxiv_math_category(default_category) or _clean_text(default_category)


def parse_oai_pmh_page(xml_text: str) -> tuple[list[dict[str, Any]], str | None]:
    """Parse one arXiv OAI-PMH ListRecords XML page into (records, next_resumption_token)."""
    root = ET.fromstring(xml_text)
    err = root.find("oai:error", _OAI_NS)
    if err is not None:
        code = (err.attrib.get("code") or "").strip()
        if code == "noRecordsMatch":
            return [], None
        msg = _clean_text(err.text) or code or "OAI-PMH error"
        raise ValueError(f"OAI-PMH error ({code}): {msg}")

    list_records = root.find("oai:ListRecords", _OAI_NS)
    if list_records is None:
        return [], None

    records: list[dict[str, Any]] = []
    for rec in list_records.findall("oai:record", _OAI_NS):
        header = rec.find("oai:header", _OAI_NS)
        if header is not None and header.attrib.get("status") == "deleted":
            continue
        datestamp = _valid_iso_date_prefix(header.findtext("oai:datestamp", "", _OAI_NS) if header is not None else "")
        meta = rec.find("oai:metadata/arxiv:arXiv", _OAI_NS)
        if meta is None:
            continue
        raw_id = _clean_text(meta.findtext("arxiv:id", "", _OAI_NS))
        clean_id = normalize_arxiv_id(raw_id)
        if not clean_id:
            continue
        title = _clean_text(meta.findtext("arxiv:title", "", _OAI_NS))
        abstract = _clean_text(meta.findtext("arxiv:abstract", "", _OAI_NS))
        created = _valid_iso_date_prefix(meta.findtext("arxiv:created", "", _OAI_NS))
        updated = _valid_iso_date_prefix(meta.findtext("arxiv:updated", "", _OAI_NS))
        raw_cats = _clean_text(meta.findtext("arxiv:categories", "", _OAI_NS)).split()
        primary_raw = raw_cats[0] if raw_cats else ""
        primary_cat = normalize_arxiv_math_category(primary_raw)
        records.append(
            {
                "arxiv_id": clean_id,
                "id": f"arxiv-{clean_id}",
                "title": title,
                "abstract": abstract,
                "created": created or datestamp,
                "updated": updated or datestamp,
                "primary_category": primary_cat,
                "raw_categories": raw_cats,
                "url": f"https://arxiv.org/abs/{clean_id}",
            }
        )

    token_el = list_records.find("oai:resumptionToken", _OAI_NS)
    next_token = _clean_text(token_el.text) if token_el is not None else ""
    return records, (next_token or None)


def parse_datacite_arxiv_records(payload: Mapping[str, Any], default_category: str = "") -> list[dict[str, Any]]:
    """Parse a DataCite prefix=10.48550 JSON payload into normalized arXiv record dicts."""
    items = payload.get("data") if isinstance(payload, Mapping) else None
    if not isinstance(items, list):
        return []
    out: list[dict[str, Any]] = []
    for item in items:
        if not isinstance(item, Mapping):
            continue
        attrs = item.get("attributes")
        if not isinstance(attrs, Mapping):
            attrs = {}
        raw_doi = _clean_text(item.get("id") or attrs.get("doi"))
        clean_id = normalize_arxiv_id(raw_doi)
        if not clean_id:
            continue
        url = f"https://arxiv.org/abs/{clean_id}"
        doi_url = f"https://doi.org/{raw_doi}" if raw_doi else ""
        title = _datacite_title(attrs) or url
        abstract = _datacite_abstract(attrs)
        date_str = _datacite_date(attrs)
        primary_cat = _datacite_primary_category(attrs, default_category=default_category)
        out.append(
            {
                "arxiv_id": clean_id,
                "id": f"arxiv-{clean_id}",
                "title": title,
                "abstract": abstract,
                "created": date_str,
                "primary_category": primary_cat,
                "url": url,
                "doi_url": doi_url,
            }
        )
    return out


def _round_robin_arxiv(
    buckets: Mapping[str, list[dict[str, Any]]],
    categories: Sequence[str],
    max_entries: int,
) -> list[dict[str, Any]]:
    ordered_iters = []
    for cat in categories:
        bucket = buckets.get(cat)
        if bucket:
            ordered_iters.append(iter(sorted(bucket, key=lambda r: (r.get("created", ""), r["id"]), reverse=True)))
    deduped: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    iters = ordered_iters
    while iters:
        next_iters = []
        for it in iters:
            for item in it:
                key = item["id"].lower()
                if key in seen_ids:
                    continue
                seen_ids.add(key)
                deduped.append(
                    {
                        "id": item["id"],
                        "collection": ARXIV_COLLECTION,
                        "title": item["title"],
                        "area": item["primary_category"],
                        "url": item["url"],
                        "source_registry": ARXIV_SOURCE_REGISTRY,
                    }
                )
                if max_entries and len(deduped) >= max_entries:
                    return deduped
                next_iters.append(it)
                break
        iters = next_iters
    return deduped


def fetch_arxiv_recent_open_problems(
    *,
    categories: Sequence[str] = tuple(ALL_MATH_ARXIV_CATEGORIES.keys()),
    days: int = ARXIV_WINDOW_DAYS,
    max_entries: int = ARXIV_MAX_ENTRIES,
    max_oai_pages: int = ARXIV_MAX_OAI_PAGES,
    now: datetime.datetime | None = None,
    classifier: Callable[[str, str], bool] = arxiv_poses_open_problem,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    sleep: Callable[[float], None] | None = None,
    oai_pause: float = ARXIV_OAI_PAUSE,
    timeout: int = 30,
) -> VenueFetchResult:
    """Fetch recent open-problem arXiv preprints across all math.* categories via OAI-PMH with DataCite fallback."""
    canon_cats = tuple(dict.fromkeys(normalize_arxiv_math_category(c) or _clean_text(c) for c in categories if _clean_text(c)))
    if not canon_cats:
        return VenueFetchResult(status="ok", backend="oai_pmh", items=[], error="")

    now_dt = now or datetime.datetime.now(datetime.timezone.utc)
    if now_dt.tzinfo is None:
        now_dt = now_dt.replace(tzinfo=datetime.timezone.utc)
    cutoff_date = (now_dt - datetime.timedelta(days=days)).date().isoformat() if days and days > 0 else ""

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"oai:{cutoff_date}:{max_entries}:{','.join(canon_cats)}"
    cached = read_venue_cache(resolved_cache, "arxiv_recent", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend=str(cached.get("backend") or "oai_pmh"),
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    wait = sleep if sleep is not None else (time.sleep if http_get is None else (lambda _s: None))
    allowed = set(canon_cats)
    headers = {"User-Agent": USER_AGENT, "Accept": "application/xml, text/xml"}

    # Primary: arXiv OAI-PMH bulk math harvest
    oai_error = ""
    oai_rate_limited = False
    oai_buckets: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    oai_ok = False
    try:
        token: str | None = None
        for page_idx in range(max(1, int(max_oai_pages))):
            if page_idx > 0 and oai_pause > 0:
                wait(oai_pause)
            if token:
                url = f"{ARXIV_OAI_URL}?verb=ListRecords&resumptionToken={urllib.parse.quote(token, safe='')}"
            else:
                params = {"verb": "ListRecords", "metadataPrefix": "arXiv", "set": "math"}
                if cutoff_date:
                    params["from"] = cutoff_date
                url = f"{ARXIV_OAI_URL}?{urllib.parse.urlencode(params)}"

            resp = _call_http(http_get, url, headers, timeout)
            if resp.status == 503:
                retry_after = int(resp.headers.get("retry-after", "0") or "0")
                if 0 < retry_after <= 30:
                    wait(retry_after)
                    resp = _call_http(http_get, url, headers, timeout)
            if resp.status == 429:
                oai_rate_limited = True
                oai_error = "OAI-PMH HTTP 429 (rate-limited)"
                break
            if resp.status != 200:
                oai_error = f"OAI-PMH HTTP {resp.status}"
                break

            records, next_token = parse_oai_pmh_page(resp.body)
            oai_ok = True
            for rec in records:
                cat = rec["primary_category"]
                if cat not in allowed:
                    continue
                if cutoff_date and rec["created"] and rec["created"] < cutoff_date:
                    continue
                if not rec["title"] or not classifier(rec["title"], rec["abstract"]):
                    continue
                oai_buckets[cat].append(rec)
            if not next_token:
                break
            token = next_token
    except Exception as exc:
        oai_error = f"OAI-PMH error: {exc}"

    if oai_ok and not oai_error:
        items = _round_robin_arxiv(oai_buckets, canon_cats, max_entries)
        write_venue_cache(
            resolved_cache,
            "arxiv_recent",
            cache_key,
            {"status": "ok", "backend": "oai_pmh", "items": items, "error": ""},
        )
        return VenueFetchResult(status="ok", backend="oai_pmh", items=items, error="")

    # Fallback: DataCite prefix=10.48550 per category
    dc_headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    dc_buckets: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    dc_succeeded = 0
    dc_errors: list[str] = []
    dc_rate_limited = False
    for cat in canon_cats:
        q = f'subjects.subject:"{cat}"'
        if cutoff_date:
            q = f"{q} AND created:[{cutoff_date} TO *]"
        params = {
            "prefix": ARXIV_DOI_PREFIX,
            "query": q,
            "page[size]": "50",
            "sort": "-created",
        }
        url = f"{DATACITE_API_URL}?{urllib.parse.urlencode(params)}"
        try:
            resp = _call_http(http_get, url, dc_headers, timeout)
        except Exception as exc:
            dc_errors.append(f"{cat}: {exc}")
            continue
        if resp.status == 429:
            dc_rate_limited = True
            dc_errors.append(f"{cat}: HTTP 429")
            continue
        if resp.status != 200:
            dc_errors.append(f"{cat}: HTTP {resp.status}")
            continue
        try:
            payload = json.loads(resp.body)
        except json.JSONDecodeError as exc:
            dc_errors.append(f"{cat}: JSON error ({exc})")
            continue
        dc_succeeded += 1
        for rec in parse_datacite_arxiv_records(payload, default_category=cat):
            rec_cat = rec["primary_category"] or cat
            if rec_cat not in allowed:
                rec_cat = cat
                rec["primary_category"] = cat
            if cutoff_date and rec["created"] and rec["created"] < cutoff_date:
                continue
            if not rec["title"] or not classifier(rec["title"], rec["abstract"]):
                continue
            dc_buckets[rec_cat].append(rec)

    if dc_succeeded > 0:
        items = _round_robin_arxiv(dc_buckets, canon_cats, max_entries)
        err_note = oai_error or "OAI-PMH fallback to DataCite"
        write_venue_cache(
            resolved_cache,
            "arxiv_recent",
            cache_key,
            {"status": "fallback_ok", "backend": "datacite", "items": items, "error": err_note},
        )
        return VenueFetchResult(status="fallback_ok", backend="datacite", items=items, error=err_note)

    combined_err = "; ".join(part for part in (oai_error, "; ".join(dc_errors[:3])) if part)
    final_status: VenueStatus = "rate_limited" if (oai_rate_limited or dc_rate_limited) else "error"
    return VenueFetchResult(status=final_status, backend="datacite", items=[], error=combined_err)


def _parse_arxiv_atom_drift(xml_text: str) -> list[dict[str, Any]]:
    root = ET.fromstring(xml_text)
    hits: list[dict[str, Any]] = []
    for entry in root.findall("atom:entry", _ATOM_NS):
        raw_id = (entry.findtext("atom:id", "", _ATOM_NS) or "").strip()
        if not raw_id:
            continue
        aid = normalize_arxiv_id(raw_id)
        url = f"https://arxiv.org/abs/{aid}" if aid else raw_id
        title = _clean_text(entry.findtext("atom:title", "", _ATOM_NS)) or url
        published = _valid_iso_date_prefix(
            entry.findtext("atom:published", "", _ATOM_NS)
            or entry.findtext("atom:updated", "", _ATOM_NS)
        )
        links = [raw_id]
        for link_el in entry.findall("atom:link", _ATOM_NS):
            href = (link_el.attrib.get("href") or "").strip()
            if href:
                links.append(href)
        extra = list(dict.fromkeys(u for u in links if u and u != url))
        hits.append({"venue": "arxiv", "title": title, "url": url, "date": published, "extra_urls": extra})
    return hits


def fetch_arxiv_drift(
    query: str,
    latest_date: str,
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    allow_atom_fallback: bool = True,
    timeout: int = 20,
) -> VenueFetchResult:
    """Query arXiv works via DataCite prefix=10.48550 primary, with optional Atom fallback and 24h cache."""
    cleaned = _clean_text(query)
    if not cleaned:
        return VenueFetchResult(status="ok", backend="datacite", items=[], error="")

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    dc_query = _format_datacite_phrase_query(cleaned)
    cache_key = f"arxiv_drift:{dc_query.lower()}:{latest_date}"
    cached = read_venue_cache(resolved_cache, "arxiv_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend=str(cached.get("backend") or "datacite"),
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    dc_params = {
        "prefix": ARXIV_DOI_PREFIX,
        "query": dc_query,
        "page[size]": "10",
        "sort": "-created",
    }
    dc_url = f"{DATACITE_API_URL}?{urllib.parse.urlencode(dc_params)}"
    dc_headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    dc_error = ""
    dc_rate_limited = False
    try:
        resp = _call_http(http_get, dc_url, dc_headers, timeout)
        if resp.status == 200:
            payload = json.loads(resp.body)
            records = parse_datacite_arxiv_records(payload)
            items = []
            for rec in records:
                if not query_matches_text(cleaned, rec["title"], rec["abstract"]):
                    continue
                extra = [rec["doi_url"]] if rec.get("doi_url") else []
                items.append(
                    {
                        "venue": "arxiv",
                        "title": rec["title"],
                        "url": rec["url"],
                        "date": rec["created"],
                        "extra_urls": extra,
                    }
                )
            if items:
                write_venue_cache(
                    resolved_cache,
                    "arxiv_drift",
                    cache_key,
                    {"status": "ok", "backend": "datacite", "items": items, "error": ""},
                )
            return VenueFetchResult(status="ok", backend="datacite", items=items, error="", fetched_at=_utc_now_iso())
        dc_rate_limited = resp.status == 429
        dc_error = f"DataCite HTTP {resp.status}"
    except Exception as exc:
        dc_error = f"DataCite error: {exc}"

    if not allow_atom_fallback:
        return VenueFetchResult(
            status="rate_limited" if dc_rate_limited else "error",
            backend="datacite",
            items=[],
            error=dc_error,
        )

    atom_q = _format_arxiv_atom_query(cleaned)
    if not atom_q:
        return VenueFetchResult(status="error", backend="datacite", items=[], error=dc_error)
    atom_url = f"{ARXIV_API_URL}?{urllib.parse.urlencode({'search_query': atom_q, 'sortBy': 'submittedDate', 'sortOrder': 'descending', 'max_results': '5'})}"
    try:
        atom_resp = _call_http(http_get, atom_url, {"User-Agent": USER_AGENT}, timeout)
        if atom_resp.status == 200:
            items = _parse_arxiv_atom_drift(atom_resp.body)
            if items:
                write_venue_cache(
                    resolved_cache,
                    "arxiv_drift",
                    cache_key,
                    {"status": "fallback_ok", "backend": "arxiv_atom", "items": items, "error": dc_error},
                )
            return VenueFetchResult(status="fallback_ok", backend="arxiv_atom", items=items, error=dc_error, fetched_at=_utc_now_iso())
        atom_err = f"arXiv Atom HTTP {atom_resp.status}"
        status: VenueStatus = "rate_limited" if (dc_rate_limited or atom_resp.status == 429) else "error"
        return VenueFetchResult(status=status, backend="arxiv_atom", items=[], error=f"{dc_error}; {atom_err}")
    except Exception as exc:
        return VenueFetchResult(
            status="rate_limited" if dc_rate_limited else "error",
            backend="arxiv_atom",
            items=[],
            error=f"{dc_error}; arXiv Atom error: {exc}",
        )


def _format_zenodo_query(query: str) -> str:
    phrases, tokens = _extract_query_parts(query)
    parts = [f'"{p.replace(chr(34), "")}"' for p in phrases]
    parts.extend(tokens)
    if parts:
        return " AND ".join(parts)
    cleaned = _clean_text(query).strip('"')
    return f'"{cleaned}"' if " " in cleaned else cleaned


def is_self_zenodo_record(hit: Mapping[str, Any]) -> bool:
    """Return True when a Zenodo API hit belongs to the Truth Mines repository archive."""
    if not isinstance(hit, Mapping):
        return False
    for id_field in ("conceptrecid", "id"):
        if _clean_text(hit.get(id_field)) == TRUTH_MINES_ZENODO_CONCEPT_ID:
            return True
    meta = hit.get("metadata")
    if not isinstance(meta, Mapping):
        meta = {}
    candidates: list[str] = [
        _clean_text(hit.get("conceptdoi")),
        _clean_text(hit.get("doi")),
        _clean_text(hit.get("doi_url")),
        _clean_text(meta.get("doi")),
    ]
    links = hit.get("links")
    if isinstance(links, Mapping):
        candidates.extend(_clean_text(val) for val in links.values())
    related = meta.get("related_identifiers")
    if isinstance(related, list):
        for rel in related:
            if isinstance(rel, Mapping):
                candidates.append(_clean_text(rel.get("identifier")))
            elif rel:
                candidates.append(_clean_text(rel))
    return any(
        cand and (_SELF_ZENODO_DOI_RE.search(cand) or _SELF_REPO_SLUG_RE.search(cand))
        for cand in candidates
    )


def parse_zenodo_records(payload: Mapping[str, Any], query: str = "") -> list[dict[str, Any]]:
    """Parse Zenodo REST API hits into normalized drift hit dicts with strict phrase and title filtering."""
    hits_obj = payload.get("hits") if isinstance(payload, Mapping) else None
    raw_hits = hits_obj.get("hits") if isinstance(hits_obj, Mapping) else None
    if not isinstance(raw_hits, list):
        return []
    out: list[dict[str, Any]] = []
    seen_concepts: set[str] = set()
    for hit in raw_hits:
        if not isinstance(hit, Mapping):
            continue
        if is_self_zenodo_record(hit):
            continue
        meta = hit.get("metadata")
        if not isinstance(meta, Mapping):
            meta = {}
        title = _clean_text(meta.get("title") or hit.get("title"))
        desc = _clean_text(meta.get("description"))
        if query and not (query_matches_text(query, title, desc) and query_matches_title(query, title)):
            continue
        concept_id = _clean_text(hit.get("conceptrecid") or hit.get("conceptdoi") or hit.get("id"))
        if concept_id and concept_id in seen_concepts:
            continue
        if concept_id:
            seen_concepts.add(concept_id)
        doi = _clean_text(hit.get("doi") or meta.get("doi"))
        doi_url = _clean_text(hit.get("doi_url")) or (f"https://doi.org/{doi}" if doi else "")
        links = hit.get("links") if isinstance(hit.get("links"), Mapping) else {}
        html_url = _clean_text(links.get("self_html") or links.get("html"))
        rec_id = _clean_text(hit.get("id"))
        fallback_url = f"https://zenodo.org/records/{rec_id}" if rec_id else ""
        url = doi_url or html_url or fallback_url
        if not url:
            continue
        pub_date = _valid_iso_date_prefix(meta.get("publication_date")) or _valid_iso_date_prefix(hit.get("created"))
        extra: list[str] = []
        concept_doi = _clean_text(hit.get("conceptdoi"))
        if concept_doi:
            extra.append(f"https://doi.org/{concept_doi}")
        if html_url and html_url != url:
            extra.append(html_url)
        related = meta.get("related_identifiers")
        if isinstance(related, list):
            for rel in related:
                if isinstance(rel, Mapping):
                    ident = _clean_text(rel.get("identifier"))
                    if ident.startswith(("http://", "https://")):
                        extra.append(ident)
                    elif ident.startswith("10."):
                        extra.append(f"https://doi.org/{ident}")
        out.append(
            {
                "venue": "zenodo",
                "title": title or url,
                "url": url,
                "date": pub_date,
                "extra_urls": list(dict.fromkeys(u for u in extra if u and u != url)),
            }
        )
    return out


def fetch_zenodo_drift(
    query: str,
    latest_date: str,
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    sleep: Callable[[float], None] | None = None,
    pause: float = ZENODO_REQUEST_PAUSE,
    timeout: int = 10,
) -> VenueFetchResult:
    """Query Zenodo REST API for concept-grouped recent records with polite rate limiting and 24h cache."""
    global _LAST_ZENODO_TS
    cleaned = _clean_text(query)
    if not cleaned:
        return VenueFetchResult(status="ok", backend="zenodo", items=[], error="")

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"zenodo_drift:{cleaned.lower()}:{latest_date}"
    cached = read_venue_cache(resolved_cache, "zenodo_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached.get("items"):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="zenodo",
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    if http_get is None and pause > 0:
        wait = sleep if sleep is not None else time.sleep
        elapsed = time.monotonic() - _LAST_ZENODO_TS
        if _LAST_ZENODO_TS > 0 and elapsed < pause:
            wait(pause - elapsed)
        _LAST_ZENODO_TS = time.monotonic()
    elif sleep is not None and pause > 0:
        sleep(pause)

    params = {
        "q": _format_zenodo_query(cleaned),
        "sort": "mostrecent",
        "size": "10",
    }
    url = f"{ZENODO_RECORDS_URL}?{urllib.parse.urlencode(params)}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    try:
        resp = _call_http(http_get, url, headers, timeout)
    except Exception as exc:
        return VenueFetchResult(status="error", backend="zenodo", items=[], error=f"Zenodo error: {exc}")
    if resp.status != 200:
        return VenueFetchResult(
            status=_status_for_http(resp.status),
            backend="zenodo",
            items=[],
            error=f"Zenodo HTTP {resp.status}",
        )
    try:
        payload = json.loads(resp.body)
    except json.JSONDecodeError as exc:
        return VenueFetchResult(status="error", backend="zenodo", items=[], error=f"Zenodo JSON error: {exc}")

    items = parse_zenodo_records(payload, query=cleaned)
    fetched_at = _utc_now_iso()
    if items:
        write_venue_cache(
            resolved_cache,
            "zenodo_drift",
            cache_key,
            {"status": "ok", "backend": "zenodo", "items": items, "error": ""},
        )
    return VenueFetchResult(status="ok", backend="zenodo", items=items, error="", fetched_at=fetched_at)


DATACITE_FEED_CHUNK = datetime.timedelta(hours=6)
DATACITE_FEED_MAX_CHUNKS = 12
DATACITE_FEED_MAX_PAGES_PER_CHUNK = 64


def _datacite_doi(value: object) -> str:
    doi = _clean_text(value).lower().removeprefix("https://doi.org/").removeprefix("doi:")
    return doi if re.fullmatch(r"10\.\d{4,9}/\S+", doi) else ""


def _datacite_version_root(attrs: Mapping[str, Any], doi: str) -> str:
    identifiers = attrs.get("relatedIdentifiers")
    if isinstance(identifiers, list):
        for rel in identifiers:
            if isinstance(rel, Mapping) and _clean_text(rel.get("relationType")).lower() == "isversionof":
                parent = _datacite_doi(rel.get("relatedIdentifier"))
                if parent:
                    return parent
    return doi


@dataclasses.dataclass(frozen=True)
class _DataCiteMatch:
    doi: str
    registered: datetime.datetime
    title: str
    problem_ids: tuple[str, ...]

    def priority(self, root: str) -> tuple[bool, datetime.datetime, str]:
        return self.doi != root, self.registered, self.doi


@dataclasses.dataclass(frozen=True)
class _DataCiteQueries:
    queries: Sequence[tuple[str, _LocalQuery]]
    by_anchor_prefix: Mapping[str, list[int]]

    @classmethod
    def compile(cls, queries: Sequence[tuple[str, str]]) -> _DataCiteQueries:
        compiled = {query: _compile_local_query(query) for query in dict.fromkeys(query for _, query in queries if query)}
        indexed = [(problem_id, compiled[query]) for problem_id, query in queries if query]
        anchors: dict[str, list[int]] = collections.defaultdict(list)
        for index, (_, query) in enumerate(indexed):
            for prefix in {anchor[:3] for anchor in query.title_anchors() if anchor}:
                anchors[prefix].append(index)
        return cls(indexed, anchors)

    def matching_problems(self, title: str, attrs: Mapping[str, Any]) -> tuple[str, ...]:
        folded_title = _fold_title_text(title)
        candidates = {
            index
            for offset in range(len(folded_title))
            for length in (1, 2, 3)
            for index in self.by_anchor_prefix.get(folded_title[offset:offset + length], ())
        }
        title_matches = []
        for index in sorted(candidates):
            problem_id, query = self.queries[index]
            if query.matches_title(folded_title):
                title_matches.append((problem_id, query))
        if not title_matches:
            return ()
        folded_text = f"{folded_title} {_fold_title_text(_datacite_abstract(attrs))}".strip()
        return tuple(dict.fromkeys(
            problem_id for problem_id, query in title_matches if query.matches_text(folded_text)
        ))


def _match_datacite_chunk(
    queries: _DataCiteQueries,
    start: datetime.datetime,
    end: datetime.datetime,
    http_get: HttpCallable | None,
    timeout: int,
) -> tuple[VenueStatus, str, dict[str, _DataCiteMatch]]:
    params = {
        "prefix": "10.5281",
        "query": f"registered:[{start:%Y-%m-%dT%H:%M:%SZ} TO {end:%Y-%m-%dT%H:%M:%SZ}]",
        "page[size]": "1000",
        "page[cursor]": "*",
        "sort": "registered",
    }
    url = f"{DATACITE_API_URL}?{urllib.parse.urlencode(params)}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    matches: dict[str, _DataCiteMatch] = {}
    seen_urls: set[str] = set()
    try:
        for _ in range(DATACITE_FEED_MAX_PAGES_PER_CHUNK):
            if url in seen_urls:
                raise ValueError("DataCite cursor repeated")
            seen_urls.add(url)
            response = _call_http(http_get, url, headers, timeout)
            if response.status != 200:
                return _status_for_http(response.status), f"DataCite HTTP {response.status}", {}
            payload = json.loads(response.body)
            page = payload.get("data") if isinstance(payload, Mapping) else None
            if not isinstance(page, list):
                raise ValueError("DataCite response has no data array")
            for item in page:
                attrs = item.get("attributes") if isinstance(item, Mapping) else None
                if not isinstance(attrs, Mapping):
                    continue
                doi = _datacite_doi(item.get("id") or attrs.get("doi"))
                try:
                    registered = datetime.datetime.fromisoformat(_clean_text(attrs.get("registered")).replace("Z", "+00:00"))
                except ValueError:
                    continue
                if not doi or registered.tzinfo is None or not start <= registered <= end:
                    continue
                root = _datacite_version_root(attrs, doi)
                previous = matches.get(root)
                if previous is not None and previous.priority(root) >= (doi != root, registered, doi):
                    continue
                title = _datacite_title(attrs)
                problem_ids = queries.matching_problems(title, attrs)
                matches[root] = _DataCiteMatch(doi, registered, title if problem_ids else "", problem_ids)
            links = payload.get("links") if isinstance(payload, Mapping) else None
            url = _clean_text(links.get("next")) if isinstance(links, Mapping) else ""
            if not url:
                return "ok", "", matches
    except Exception as exc:
        return "error", f"DataCite error: {exc}", {}
    return "error", "DataCite page limit reached before completing chunk", {}


def fetch_datacite_registered_window(
    queries: Sequence[tuple[str, str]],
    start: str,
    end: str,
    *,
    http_get: HttpCallable | None = None,
    timeout: int = 20,
) -> VenueFetchResult:
    """Match bounded chunks and return hits and coverage from fully read chunks."""
    try:
        start_dt = datetime.datetime.fromisoformat(start.replace("Z", "+00:00"))
        end_dt = datetime.datetime.fromisoformat(end.replace("Z", "+00:00"))
        if start_dt.tzinfo is None or end_dt.tzinfo is None or start_dt > end_dt:
            raise ValueError("invalid registered window")
        start_dt = start_dt.astimezone(datetime.timezone.utc)
        end_dt = end_dt.astimezone(datetime.timezone.utc)
    except ValueError:
        return VenueFetchResult("error", "datacite", [], "invalid registered window", complete=False)

    compiled_queries = _DataCiteQueries.compile(queries)
    chunk_windows: list[tuple[datetime.datetime, datetime.datetime]] = []
    cursor = start_dt
    hit_chunk_limit = False
    for _ in range(DATACITE_FEED_MAX_CHUNKS):
        chunk_end = min(cursor + DATACITE_FEED_CHUNK, end_dt)
        chunk_windows.append((cursor, chunk_end))
        if chunk_end == end_dt:
            break
        cursor = chunk_end
    else:
        hit_chunk_limit = True

    newest_by_root: dict[str, _DataCiteMatch] = {}
    covered_until = ""
    fetched_at = ""
    status: VenueStatus = "ok"
    error = ""

    def _fold_chunk(
        chunk_end: datetime.datetime,
        chunk_status: VenueStatus,
        chunk_error: str,
        matches: dict[str, _DataCiteMatch],
    ) -> bool:
        nonlocal covered_until, fetched_at, status, error
        status, error = chunk_status, chunk_error
        if chunk_status != "ok":
            return False
        for root, match in matches.items():
            previous = newest_by_root.get(root)
            if previous is None or match.priority(root) > previous.priority(root):
                newest_by_root[root] = match
        covered_until = f"{chunk_end:%Y-%m-%dT%H:%M:%SZ}"
        if not fetched_at:
            fetched_at = _utc_now_iso()
        return True

    completed_all_chunks = True
    if http_get is None and len(chunk_windows) > 1:
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            chunk_futures = [
                (
                    chunk_end,
                    pool.submit(_match_datacite_chunk, compiled_queries, chunk_start, chunk_end, None, timeout),
                )
                for chunk_start, chunk_end in chunk_windows
            ]
            for chunk_end, future in chunk_futures:
                chunk_status, chunk_error, matches = future.result()
                if not _fold_chunk(chunk_end, chunk_status, chunk_error, matches):
                    completed_all_chunks = False
                    break
    else:
        for chunk_start, chunk_end in chunk_windows:
            chunk_status, chunk_error, matches = _match_datacite_chunk(
                compiled_queries, chunk_start, chunk_end, http_get, timeout
            )
            if not _fold_chunk(chunk_end, chunk_status, chunk_error, matches):
                completed_all_chunks = False
                break

    if completed_all_chunks and hit_chunk_limit:
        error = "DataCite chunk limit reached before completing window"

    results = [
        {
            "venue": "zenodo_datacite",
            "problem_id": problem_id,
            "title": match.title,
            "url": f"https://doi.org/{match.doi}",
            "date": match.registered.date().isoformat(),
            "registered": f"{match.registered:%Y-%m-%dT%H:%M:%SZ}",
            "concept_doi": root,
            "extra_urls": [f"https://doi.org/{root}"] if root != match.doi else [],
        }
        for root, match in sorted(newest_by_root.items())
        for problem_id in match.problem_ids
    ]
    return VenueFetchResult(
        status, "datacite", results, error=error, fetched_at=fetched_at,
        covered_until=covered_until, complete=not error,
    )


def _extract_embedded_urls(text: str) -> list[str]:
    urls: list[str] = []
    for raw in _URL_RE.findall(str(text or "")):
        cleaned = raw.rstrip(".,;:)`]>*_")
        if cleaned and ("doi.org/" in cleaned.lower() or "arxiv.org/" in cleaned.lower()):
            urls.append(cleaned)
    return urls


def _normalize_hexagon_work(work: Mapping[str, Any]) -> dict[str, Any] | None:
    ident = _clean_text(work.get("identifier") or work.get("id"))
    if not ident:
        return None
    title = _clean_text(work.get("title")) or ident
    abstract = _clean_text(work.get("abstract"))
    comments = _clean_text(work.get("comments"))
    links = work.get("links") if isinstance(work.get("links"), Mapping) else {}
    record_url = _clean_text(links.get("record")) or f"https://hexagonmath.org/abs/{ident}"
    pub_date = _valid_iso_date_prefix(work.get("publishedAt")) or _valid_iso_date_prefix(work.get("createdAt"))
    raw_subject = _clean_text(work.get("subject"))
    subject = normalize_arxiv_math_category(raw_subject) or raw_subject
    cross_raw = work.get("crossListSubjects")
    cross_subjects = [
        normalize_arxiv_math_category(s) or _clean_text(s)
        for s in (cross_raw if isinstance(cross_raw, list) else ())
        if _clean_text(s)
    ]
    arxiv_id = normalize_arxiv_id(work.get("arxivId"))
    doi = _clean_text(work.get("doi"))
    extra_urls: list[str] = []
    if arxiv_id:
        extra_urls.append(f"https://arxiv.org/abs/{arxiv_id}")
    if doi:
        extra_urls.append(doi if doi.startswith("http") else f"https://doi.org/{doi}")
    extra_urls.extend(_extract_embedded_urls(comments))
    return {
        "identifier": ident,
        "id": f"hexagon-{ident.lower()}",
        "title": title,
        "abstract": abstract,
        "comments": comments,
        "subject": subject,
        "cross_list_subjects": cross_subjects,
        "date": pub_date,
        "arxiv_id": arxiv_id,
        "doi": doi,
        "url": record_url,
        "extra_urls": list(dict.fromkeys(u for u in extra_urls if u and u != record_url)),
    }


def fetch_hexagon_drift(
    query: str,
    latest_date: str,
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Query HexagonMath JSON API for matching works with 24h local cache."""
    cleaned = _clean_text(query)
    if not cleaned:
        return VenueFetchResult(status="ok", backend="hexagon", items=[], error="")

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"hexagon_drift:{cleaned.lower()}:{latest_date}"
    cached = read_venue_cache(resolved_cache, "hexagon_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="hexagon",
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    search_term = cleaned.replace('"', "").strip().encode("utf-8")[:HEXAGON_SEARCH_MAX_BYTES]
    search_term = search_term.decode("utf-8", errors="ignore").rstrip()
    url = f"{HEXAGON_WORKS_URL}?{urllib.parse.urlencode({'q': search_term, 'limit': '10'})}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    try:
        resp = _call_http(http_get, url, headers, timeout)
    except Exception as exc:
        return VenueFetchResult(status="error", backend="hexagon", items=[], error=f"HexagonMath error: {exc}")
    if resp.status != 200:
        return VenueFetchResult(
            status=_status_for_http(resp.status),
            backend="hexagon",
            items=[],
            error=f"HexagonMath HTTP {resp.status}",
        )
    try:
        payload = json.loads(resp.body)
    except json.JSONDecodeError as exc:
        return VenueFetchResult(status="error", backend="hexagon", items=[], error=f"HexagonMath JSON error: {exc}")

    works = payload.get("works") if isinstance(payload, Mapping) else None
    items: list[dict[str, Any]] = []
    if isinstance(works, list):
        for raw_work in works:
            if not isinstance(raw_work, Mapping):
                continue
            norm = _normalize_hexagon_work(raw_work)
            if norm is None:
                continue
            if not query_matches_text(cleaned, norm["title"], norm["abstract"], norm["comments"]):
                continue
            items.append(
                {
                    "venue": "hexagon",
                    "title": norm["title"],
                    "url": norm["url"],
                    "date": norm["date"],
                    "extra_urls": norm["extra_urls"],
                }
            )
    if items:
        write_venue_cache(
            resolved_cache,
            "hexagon_drift",
            cache_key,
            {"status": "ok", "backend": "hexagon", "items": items, "error": ""},
        )
    return VenueFetchResult(status="ok", backend="hexagon", items=items, error="", fetched_at=_utc_now_iso())


def _normalize_palomar_entry(entry: Mapping[str, Any]) -> dict[str, Any] | None:
    entry_id = _clean_text(entry.get("id"))
    if not entry_id:
        return None
    status = _clean_text(entry.get("status")).lower()
    if status in ("withdrawn", "retracted", "deleted"):
        return None
    version_raw = entry.get("version")
    version = str(version_raw).strip() if version_raw is not None and str(version_raw).strip() else "1"
    title = _clean_text(entry.get("title")) or entry_id
    abstract = _clean_text(entry.get("abstract"))
    pub_date = _valid_iso_date_prefix(entry.get("published_at"))
    source = entry.get("source") if isinstance(entry.get("source"), Mapping) else {}
    repo = _clean_text(source.get("repository"))
    formalization = entry.get("formalization") if isinstance(entry.get("formalization"), Mapping) else {}
    raw_thms = formalization.get("theorem_names")
    theorem_text = (
        " ".join(_clean_text(t) for t in raw_thms if _clean_text(t))
        if isinstance(raw_thms, list)
        else ""
    )
    canonical_url = f"https://palomar-registry.org/entry?id={entry_id}&version={version}"
    extra_urls: list[str] = [
        f"https://palomar-registry.org/entry?id={entry_id}",
        f"https://palomar-registry.org/entry.html?id={entry_id}",
    ]
    if repo:
        extra_urls.append(f"https://github.com/{repo}")
    extra_urls.extend(_extract_embedded_urls(abstract))
    return {
        "id": entry_id,
        "title": title,
        "abstract": abstract,
        "theorem_text": theorem_text,
        "repo": repo,
        "date": pub_date,
        "url": canonical_url,
        "extra_urls": list(dict.fromkeys(u for u in extra_urls if u and u != canonical_url)),
    }


def fetch_palomar_drift(
    query: str,
    latest_date: str,
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Query Palomar Registry API for matching Lean 4 registrations with 24h local cache."""
    cleaned = _clean_text(query)
    if not cleaned:
        return VenueFetchResult(status="ok", backend="palomar", items=[], error="")

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"palomar_drift:entries:{cleaned.lower()}:{latest_date}"
    cached = read_venue_cache(resolved_cache, "palomar_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="palomar",
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    search_term = cleaned.replace('"', "").strip()
    url = f"{PALOMAR_RESULTS_URL}?{urllib.parse.urlencode({'q': search_term})}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    try:
        resp = _call_http(http_get, url, headers, timeout)
    except Exception as exc:
        return VenueFetchResult(status="error", backend="palomar", items=[], error=f"Palomar error: {exc}")
    if resp.status != 200:
        return VenueFetchResult(
            status=_status_for_http(resp.status),
            backend="palomar",
            items=[],
            error=f"Palomar HTTP {resp.status}",
        )
    try:
        payload = json.loads(resp.body)
    except json.JSONDecodeError as exc:
        return VenueFetchResult(status="error", backend="palomar", items=[], error=f"Palomar JSON error: {exc}")

    entries = payload.get("entries") if isinstance(payload, Mapping) else None
    items: list[dict[str, Any]] = []
    if isinstance(entries, list):
        for raw_entry in entries:
            if not isinstance(raw_entry, Mapping):
                continue
            norm = _normalize_palomar_entry(raw_entry)
            if norm is None:
                continue
            if norm["repo"] and _SELF_REPO_SLUG_RE.search(norm["repo"]):
                continue
            if not query_matches_text(
                cleaned,
                norm["title"],
                norm["abstract"],
                norm["theorem_text"],
                norm["repo"],
            ):
                continue
            items.append(
                {
                    "venue": "palomar",
                    "title": norm["title"],
                    "url": norm["url"],
                    "date": norm["date"],
                    "extra_urls": norm["extra_urls"],
                }
            )
    if items:
        write_venue_cache(
            resolved_cache,
            "palomar_drift",
            cache_key,
            {"status": "ok", "backend": "palomar", "items": items, "error": ""},
        )
    return VenueFetchResult(status="ok", backend="palomar", items=items, error="", fetched_at=_utc_now_iso())


def fetch_palomar_catalog(
    *,
    max_entries: int = 20_000,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Paginate the Palomar Registry results API up to max_entries, reporting whether the catalog was exhausted."""
    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"palomar_catalog:{max_entries}"
    complete_cache_key = "palomar_catalog:complete"
    cached = read_venue_cache(resolved_cache, "palomar_catalog", cache_key, CACHE_TTL_24H)
    if cached is None:
        complete_cached = read_venue_cache(resolved_cache, "palomar_catalog", complete_cache_key, CACHE_TTL_24H)
        if (
            isinstance(complete_cached, dict)
            and complete_cached.get("complete")
            and isinstance(complete_cached.get("items"), list)
            and (not max_entries or len(complete_cached["items"]) <= max_entries)
        ):
            cached = complete_cached
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="palomar",
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
            complete=bool(cached.get("complete", False)),
        )

    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    entries_out: list[dict[str, Any]] = []
    seen_urls: set[str] = set()
    seen_cursors: set[str] = set()
    url = PALOMAR_RESULTS_URL
    max_pages = max(20, (int(max_entries) + 24) // 25 + 20) if max_entries else 1000
    fetched_at = ""
    complete = False

    for _ in range(max_pages):
        try:
            resp = _call_http(http_get, url, headers, timeout)
        except Exception as exc:
            return VenueFetchResult("error", "palomar", entries_out, f"Palomar error: {exc}", fetched_at, complete=False)
        if resp.status != 200:
            return VenueFetchResult(
                _status_for_http(resp.status), "palomar", entries_out, f"Palomar HTTP {resp.status}",
                fetched_at, complete=False,
            )
        try:
            payload = json.loads(resp.body)
        except json.JSONDecodeError as exc:
            return VenueFetchResult("error", "palomar", entries_out, f"Palomar JSON error: {exc}", fetched_at, complete=False)

        raw_entries = payload.get("entries") if isinstance(payload, Mapping) else None
        if not isinstance(raw_entries, list):
            return VenueFetchResult(
                "error", "palomar", entries_out, "Palomar response missing entries", fetched_at, complete=False,
            )
        fetched_at = fetched_at or _utc_now_iso()
        next_cursor = _clean_text(payload.get("next")) if isinstance(payload, Mapping) else ""
        complete = not next_cursor

        for raw_entry in raw_entries:
            if max_entries and len(entries_out) >= max_entries:
                complete = False
                break
            if not isinstance(raw_entry, Mapping):
                continue
            norm = _normalize_palomar_entry(raw_entry)
            if norm is None or norm["url"] in seen_urls:
                continue
            seen_urls.add(norm["url"])
            entries_out.append(norm)

        if not next_cursor or (max_entries and len(entries_out) >= max_entries):
            break
        if next_cursor in seen_cursors:
            return VenueFetchResult(
                "error", "palomar", entries_out, "Palomar response repeated cursor", fetched_at, complete=False,
            )
        seen_cursors.add(next_cursor)
        if next_cursor.startswith(("http://", "https://")):
            url = next_cursor
        else:
            url = f"{PALOMAR_RESULTS_URL}?{urllib.parse.urlencode({'cursor': next_cursor})}"

    error = "" if complete else "Palomar catalog limit reached before the last page"
    if entries_out:
        cache_payload = {
            "status": "ok",
            "backend": "palomar",
            "items": entries_out,
            "error": error,
            "complete": complete,
            "_fetched_at": fetched_at,
        }
        write_venue_cache(resolved_cache, "palomar_catalog", cache_key, cache_payload)
        if complete:
            write_venue_cache(resolved_cache, "palomar_catalog", complete_cache_key, cache_payload)
    return VenueFetchResult("ok", "palomar", entries_out, error, fetched_at, complete=complete)


def fetch_palomar_drift_feed(
    queries: Sequence[tuple[str, str]],
    *,
    max_entries: int = 20_000,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch the Palomar catalog once and match all curated watch queries against each entry."""
    compiled = [(problem_id, _compile_local_query(query)) for problem_id, query in dict.fromkeys(queries) if query]
    if not compiled:
        return VenueFetchResult("ok", "palomar", [])

    catalog = fetch_palomar_catalog(
        max_entries=max_entries,
        http_get=http_get,
        cache_dir=cache_dir,
        timeout=timeout,
    )
    items = []
    for entry in catalog.items:
        repo = str(entry.get("repo") or "")
        if repo and _SELF_REPO_SLUG_RE.search(repo):
            continue
        text = _fold_title_text(
            " ".join(str(entry.get(field) or "") for field in ("title", "abstract", "theorem_text", "repo"))
        )
        for problem_id in dict.fromkeys(problem_id for problem_id, query in compiled if query.matches_text(text)):
            items.append({
                "venue": "palomar",
                "problem_id": problem_id,
                "title": entry["title"],
                "url": entry["url"],
                "date": entry["date"],
                "extra_urls": entry["extra_urls"],
                "checked_at": catalog.fetched_at,
            })
    return dataclasses.replace(catalog, items=items)


def parse_openalex_works_items(payload: Mapping[str, Any]) -> list[dict[str, Any]]:
    """Parse an OpenAlex Works JSON payload into normalized drift hit dicts."""
    hits: list[dict[str, Any]] = []
    results = payload.get("results") if isinstance(payload, Mapping) else None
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
        extra = list(dict.fromkeys(u for u in (work_id, doi, landing, pdf_url, arxiv_ref) if u and u != url))
        hits.append({"venue": "openalex", "title": title, "url": url, "date": pub_date, "extra_urls": extra})
    return hits


def _crossref_date(item: Mapping[str, Any], *, max_year: int) -> str:
    for field in ("published-online", "published-print", "published", "issued"):
        block = item.get(field)
        if not isinstance(block, Mapping):
            continue
        parts_list = block.get("date-parts")
        if isinstance(parts_list, list) and parts_list and isinstance(parts_list[0], list):
            parts = parts_list[0]
            if len(parts) >= 3:
                try:
                    y, m, d = int(parts[0]), int(parts[1]), int(parts[2])
                    if 1900 <= y <= max_year:
                        return datetime.date(y, m, d).isoformat()
                except (TypeError, ValueError):
                    pass
    created = item.get("created")
    if isinstance(created, Mapping):
        dt_str = _valid_iso_date_prefix(created.get("date-time"))
        if dt_str and int(dt_str[:4]) <= max_year:
            return dt_str
    return ""


def parse_crossref_works_items(
    payload: Mapping[str, Any],
    *,
    query: str = "",
    max_year: int | None = None,
) -> list[dict[str, Any]]:
    """Parse a Crossref REST API response into normalized drift hit dicts with strict relevance filtering."""
    message = payload.get("message") if isinstance(payload, Mapping) else None
    raw_items = message.get("items") if isinstance(message, Mapping) else None
    if not isinstance(raw_items, list):
        return []
    year_cap = max_year if max_year is not None else (datetime.datetime.now(datetime.timezone.utc).year + 1)
    hits: list[dict[str, Any]] = []
    for item in raw_items:
        if not isinstance(item, Mapping):
            continue
        raw_titles = item.get("title")
        title = _clean_text(raw_titles[0] if isinstance(raw_titles, list) and raw_titles else raw_titles)
        subtitle = item.get("subtitle")
        sub_text = _clean_text(subtitle[0] if isinstance(subtitle, list) and subtitle else subtitle)
        if query and not query_matches_text(query, title, sub_text):
            continue
        doi = _clean_text(item.get("DOI"))
        url = f"https://doi.org/{doi}" if doi else _clean_text(item.get("URL"))
        if not url:
            continue
        pub_date = _crossref_date(item, max_year=year_cap)
        extra = [u for u in (_clean_text(item.get("URL")),) if u and u != url]
        hits.append(
            {
                "venue": "crossref",
                "title": title or url,
                "url": url,
                "date": pub_date,
                "extra_urls": extra,
            }
        )
    return hits


def _retry_after_seconds(response: HttpResponse, default: float, maximum: float) -> float:
    value = next((value for key, value in response.headers.items() if key.lower() == "retry-after"), "")
    try:
        delay = float(int(value))
    except (ValueError, OverflowError):
        try:
            retry_at = parsedate_to_datetime(value)
            if retry_at.tzinfo is None:
                retry_at = retry_at.replace(tzinfo=datetime.timezone.utc)
            delay = retry_at.timestamp() - time.time()
        except (ValueError, OverflowError):
            delay = default
    return max(1.0, min(delay, maximum))


def fetch_openalex_or_crossref_drift(
    query: str,
    latest_date: str,
    *,
    api_key: str | None = None,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Query OpenAlex Works API, automatically falling back to Crossref REST API on HTTP 429/error."""
    global _OPENALEX_BACKOFF_UNTIL, _CROSSREF_BACKOFF_UNTIL
    cleaned = _clean_text(query)
    if not cleaned:
        return VenueFetchResult(status="ok", backend="openalex", items=[], error="")

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"openalex_drift:{cleaned.lower()}:{latest_date}"
    cached = read_venue_cache(resolved_cache, "openalex_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend=str(cached.get("backend") or "openalex"),
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
        )

    resolved_key = (api_key if api_key is not None else os.environ.get("OPENALEX_API_KEY", "")).strip()
    live_http = http_get is None
    oa_params = {
        "search": cleaned,
        "filter": f"from_publication_date:{latest_date}",
        "per-page": "5",
        "sort": "publication_date:desc",
        "select": "id,doi,display_name,publication_date,primary_location,ids",
    }
    if resolved_key:
        oa_params["api_key"] = resolved_key
    oa_url = f"{OPENALEX_WORKS_URL}?{urllib.parse.urlencode(oa_params)}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    oa_error = ""
    oa_rate_limited = False
    if live_http and time.monotonic() < _OPENALEX_BACKOFF_UNTIL:
        oa_rate_limited = True
        oa_error = "OpenAlex HTTP 429 (backoff)"
    else:
        try:
            if live_http and resolved_key:
                time.sleep(OPENALEX_REQUEST_PAUSE_SECONDS)
            resp = _call_http(http_get, oa_url, headers, timeout)
            if resp.status == 200:
                items = parse_openalex_works_items(json.loads(resp.body))
                if items:
                    write_venue_cache(
                        resolved_cache,
                        "openalex_drift",
                        cache_key,
                        {"status": "ok", "backend": "openalex", "items": items, "error": ""},
                    )
                return VenueFetchResult(status="ok", backend="openalex", items=items, error="", fetched_at=_utc_now_iso())
            oa_rate_limited = resp.status == 429
            if oa_rate_limited and live_http:
                delay = _retry_after_seconds(
                    resp, OPENALEX_RATE_LIMIT_BACKOFF_SECONDS, OPENALEX_RATE_LIMIT_BACKOFF_SECONDS,
                )
                _OPENALEX_BACKOFF_UNTIL = time.monotonic() + delay
            oa_error = f"OpenAlex HTTP {resp.status}"
        except Exception as exc:
            oa_error = f"OpenAlex error ({type(exc).__name__})"

    # Crossref REST API fallback
    cr_query = cleaned.replace('"', "").strip()
    cr_params = {
        "query.title": cr_query,
        "filter": f"from-pub-date:{latest_date}",
        "rows": "5",
    }
    cr_url = f"{CROSSREF_WORKS_URL}?{urllib.parse.urlencode(cr_params)}"
    cr_headers = {"Accept": "application/json", "User-Agent": CROSSREF_USER_AGENT}
    try:
        if live_http:
            time.sleep(max(CROSSREF_REQUEST_PAUSE_SECONDS, _CROSSREF_BACKOFF_UNTIL - time.monotonic()))
        cr_resp = _call_http(http_get, cr_url, cr_headers, timeout)
        if cr_resp.status == 429:
            if live_http:
                time.sleep(_retry_after_seconds(
                    cr_resp, CROSSREF_RATE_LIMIT_BACKOFF_SECONDS, CROSSREF_MAX_RETRY_AFTER_SECONDS,
                ))
            cr_resp = _call_http(http_get, cr_url, cr_headers, timeout)
            if cr_resp.status == 429 and live_http:
                delay = _retry_after_seconds(cr_resp, CROSSREF_RATE_LIMIT_BACKOFF_SECONDS, CROSSREF_MAX_RETRY_AFTER_SECONDS)
                _CROSSREF_BACKOFF_UNTIL = time.monotonic() + delay
        if cr_resp.status == 200:
            items = parse_crossref_works_items(json.loads(cr_resp.body), query=cleaned)
            if items:
                write_venue_cache(
                    resolved_cache,
                    "openalex_drift",
                    cache_key,
                    {"status": "fallback_ok", "backend": "crossref", "items": items, "error": oa_error},
                )
            return VenueFetchResult(status="fallback_ok", backend="crossref", items=items, error=oa_error, fetched_at=_utc_now_iso())
        cr_err = f"Crossref HTTP {cr_resp.status}"
        status: VenueStatus = "rate_limited" if (oa_rate_limited or cr_resp.status == 429) else "error"
        return VenueFetchResult(status=status, backend="crossref", items=[], error=f"{oa_error}; {cr_err}")
    except Exception as exc:
        return VenueFetchResult(
            status="rate_limited" if oa_rate_limited else "error",
            backend="crossref",
            items=[],
            error=f"{oa_error}; Crossref error: {exc}",
        )


def fetch_hexagon_works(
    *,
    max_works: int = 2500,
    page_size: int = 100,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Paginate HexagonMath works up to max_works, reporting whether the catalog was exhausted."""
    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    page_size = max(1, min(int(page_size), 100))
    cache_key = f"hexagon_works:{max_works}:{page_size}"
    complete_cache_key = f"hexagon_works:complete:{page_size}"
    cached = read_venue_cache(resolved_cache, "hexagon_works", cache_key, CACHE_TTL_24H)
    if cached is None:
        complete_cached = read_venue_cache(resolved_cache, "hexagon_works", complete_cache_key, CACHE_TTL_24H)
        if (
            isinstance(complete_cached, dict)
            and complete_cached.get("complete")
            and isinstance(complete_cached.get("items"), list)
            and (not max_works or len(complete_cached["items"]) <= max_works)
        ):
            cached = complete_cached
    if isinstance(cached, dict) and isinstance(cached.get("items"), list) and cached["items"]:
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="hexagon",
            items=cached["items"],
            error=str(cached.get("error") or ""),
            fetched_at=str(cached.get("_fetched_at") or ""),
            complete=bool(cached.get("complete", False)),
        )

    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    works_out: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    seen_cursors: set[str] = set()
    cursor = ""
    max_pages = max(1, (int(max_works) + page_size - 1) // page_size)
    reported_total: int | None = None
    fetched_at = ""
    complete = False

    for _ in range(max_pages):
        params: dict[str, str] = {"limit": str(page_size)}
        if cursor:
            params["cursor"] = cursor
        url = f"{HEXAGON_WORKS_URL}?{urllib.parse.urlencode(params)}"
        try:
            resp = _call_http(http_get, url, headers, timeout)
        except Exception as exc:
            return VenueFetchResult("error", "hexagon", works_out, f"HexagonMath error: {exc}", fetched_at, complete=False)
        if resp.status != 200:
            return VenueFetchResult(
                _status_for_http(resp.status), "hexagon", works_out, f"HexagonMath HTTP {resp.status}",
                fetched_at, complete=False,
            )
        try:
            payload = json.loads(resp.body)
        except json.JSONDecodeError as exc:
            return VenueFetchResult("error", "hexagon", works_out, f"HexagonMath JSON error: {exc}", fetched_at, complete=False)

        raw_works = payload.get("works") if isinstance(payload, Mapping) else None
        if not isinstance(raw_works, list):
            return VenueFetchResult("error", "hexagon", works_out, "HexagonMath response missing works", fetched_at, complete=False)
        fetched_at = fetched_at or _utc_now_iso()
        page_info = payload.get("page")
        has_more = isinstance(page_info, Mapping) and bool(page_info.get("has_more"))
        complete = not has_more
        if isinstance(page_info, Mapping) and reported_total is None and isinstance(page_info.get("total"), int):
            reported_total = int(page_info["total"])

        for raw_work in raw_works:
            if max_works and len(works_out) >= max_works:
                complete = False
                break
            if not isinstance(raw_work, Mapping):
                continue
            norm = _normalize_hexagon_work(raw_work)
            if norm is None or norm["id"] in seen_ids:
                continue
            seen_ids.add(norm["id"])
            if reported_total is not None:
                norm["registry_total"] = reported_total
            works_out.append(norm)

        if not has_more or (max_works and len(works_out) >= max_works):
            break
        cursor = str(page_info.get("next_cursor") or "")
        if not cursor or cursor in seen_cursors:
            return VenueFetchResult(
                "error", "hexagon", works_out, "HexagonMath response missing a new cursor", fetched_at, complete=False,
            )
        seen_cursors.add(cursor)

    error = "" if complete else "HexagonMath catalog limit reached before the last page"
    if works_out:
        cache_payload = {
            "status": "ok",
            "backend": "hexagon",
            "items": works_out,
            "error": error,
            "complete": complete,
            "_fetched_at": fetched_at,
        }
        write_venue_cache(resolved_cache, "hexagon_works", cache_key, cache_payload)
        if complete:
            write_venue_cache(resolved_cache, "hexagon_works", complete_cache_key, cache_payload)
    return VenueFetchResult("ok", "hexagon", works_out, error, fetched_at, complete=complete)


def fetch_hexagon_drift_feed(
    queries: Sequence[tuple[str, str]],
    *,
    max_works: int = 10_000,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch the catalog once and match all curated watch queries against each work."""
    compiled = [(problem_id, _compile_local_query(query)) for problem_id, query in dict.fromkeys(queries) if query]
    if not compiled:
        return VenueFetchResult("ok", "hexagon", [])

    catalog = fetch_hexagon_works(
        max_works=max_works, http_get=http_get, cache_dir=cache_dir, timeout=timeout,
    )
    items = []
    for work in catalog.items:
        text = _fold_title_text(" ".join(work[field] for field in ("title", "abstract", "comments")))
        for problem_id in dict.fromkeys(problem_id for problem_id, query in compiled if query.matches_text(text)):
            items.append({
                "venue": "hexagon", "problem_id": problem_id, "title": work["title"],
                "url": work["url"], "date": work["date"], "extra_urls": work["extra_urls"],
                "checked_at": catalog.fetched_at,
            })
    return dataclasses.replace(catalog, items=items)


class _AimplHTMLParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.current_category = ""
        self.in_category_ul = False
        self.ul_depth = 0
        self.in_link = False
        self.current_href = ""
        self.text_parts: list[str] = []
        self.entries: list[dict[str, str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        if tag == "ul":
            if self.in_category_ul:
                self.ul_depth += 1
            elif "category" in attr_map.get("class", "").split() or attr_map.get("data-category"):
                self.in_category_ul = True
                self.ul_depth = 1
                self.current_category = _clean_text(attr_map.get("data-category"))
        elif tag == "a" and self.in_category_ul:
            href = attr_map.get("href", "").strip()
            if href and not href.startswith(("#", "mailto:", "javascript:")):
                self.in_link = True
                self.current_href = href
                self.text_parts = []

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self.in_link:
            self.in_link = False
            title = _clean_text("".join(self.text_parts))
            href = self.current_href
            self.current_href = ""
            self.text_parts = []
            slug = href.strip("/").split("/")[-1]
            if slug and title and re.match(r"^[A-Za-z0-9._-]+$", slug):
                url = urllib.parse.urljoin(AIMPL_BASE_URL, href)
                self.entries.append(
                    {
                        "id": f"aimpl-{slug.lower()}",
                        "slug": slug,
                        "title": title,
                        "area": self.current_category or "Other",
                        "url": url,
                        "collection": AIMPL_COLLECTION,
                        "source_registry": AIMPL_SOURCE_REGISTRY,
                    }
                )
        elif tag == "ul" and self.in_category_ul:
            self.ul_depth -= 1
            if self.ul_depth <= 0:
                self.in_category_ul = False
                self.ul_depth = 0
                self.current_category = ""

    def handle_data(self, data: str) -> None:
        if self.in_link:
            self.text_parts.append(data)


def parse_aimpl_index(html_text: str) -> list[dict[str, Any]]:
    """Parse http://aimpl.org/ index HTML into structured AIM Problem Lists entries."""
    parser = _AimplHTMLParser()
    parser.feed(str(html_text or ""))
    parser.close()
    seen: set[str] = set()
    out: list[dict[str, Any]] = []
    for entry in parser.entries:
        key = entry["id"]
        if key in seen:
            continue
        seen.add(key)
        out.append(entry)
    return out


def fetch_aimpl_lists(
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch and parse AIM Problem Lists index (plain HTTP, cached 7 days)."""
    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = "aimpl_index:problem_lists"
    cached = read_venue_cache(resolved_cache, "aimpl", cache_key, CACHE_TTL_7D)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="aimpl_http",
            items=cached["items"],
            error=str(cached.get("error") or ""),
        )

    headers = {"User-Agent": USER_AGENT, "Accept": "text/html"}
    try:
        resp = _call_http(http_get, AIMPL_BASE_URL, headers, timeout)
    except Exception as exc:
        return VenueFetchResult(status="error", backend="aimpl_http", items=[], error=f"AIMPL error: {exc}")
    if resp.status != 200:
        return VenueFetchResult(
            status=_status_for_http(resp.status),
            backend="aimpl_http",
            items=[],
            error=f"AIMPL HTTP {resp.status}",
        )

    items = parse_aimpl_index(resp.body)
    if not items:
        return VenueFetchResult(status="error", backend="aimpl_http", items=[], error="AIMPL parsed zero lists")
    write_venue_cache(
        resolved_cache,
        "aimpl",
        cache_key,
        {"status": "ok", "backend": "aimpl_http", "items": items, "error": ""},
    )
    return VenueFetchResult(status="ok", backend="aimpl_http", items=items, error="")


def _primary_mo_tag(tags: Any) -> str:
    if not isinstance(tags, list):
        return ""
    cleaned = [_clean_text(t) for t in tags if _clean_text(t)]
    for tag in cleaned:
        if tag.lower() not in _GENERIC_MO_TAGS:
            return tag
    return cleaned[0] if cleaned else ""


def parse_mathoverflow_questions(payload: Mapping[str, Any]) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Parse a StackExchange questions response into unaccepted open-problem items and metadata."""
    raw_items = payload.get("items") if isinstance(payload, Mapping) else None
    out: list[dict[str, Any]] = []
    if isinstance(raw_items, list):
        for item in raw_items:
            if not isinstance(item, Mapping):
                continue
            if item.get("accepted_answer_id") or item.get("closed_date"):
                continue
            qid = item.get("question_id")
            if qid is None:
                continue
            title = _clean_text(html.unescape(str(item.get("title") or "")))
            link = _clean_text(item.get("link")) or f"https://mathoverflow.net/questions/{qid}"
            tags = item.get("tags") if isinstance(item.get("tags"), list) else []
            created_ts = item.get("creation_date")
            created_iso = ""
            if isinstance(created_ts, (int, float)) and created_ts > 0:
                created_iso = datetime.datetime.fromtimestamp(created_ts, tz=datetime.timezone.utc).date().isoformat()
            out.append(
                {
                    "id": f"mo-{int(qid)}",
                    "question_id": int(qid),
                    "collection": LIVE_MO_COLLECTION,
                    "title": title or f"MathOverflow {qid}",
                    "area": _primary_mo_tag(tags),
                    "tags": [str(t) for t in tags],
                    "score": int(item.get("score") or 0),
                    "created": created_iso,
                    "url": link,
                    "source_registry": LIVE_MO_SOURCE_REGISTRY,
                }
            )
    meta = {
        "has_more": bool(payload.get("has_more")) if isinstance(payload, Mapping) else False,
        "backoff": int(payload.get("backoff") or 0) if isinstance(payload, Mapping) else 0,
        "quota_remaining": int(payload.get("quota_remaining"))
        if isinstance(payload, Mapping) and payload.get("quota_remaining") is not None
        else None,
    }
    return out, meta


def fetch_mathoverflow_open_problems(
    *,
    pagesize: int = 100,
    max_pages: int = 2,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    sleep: Callable[[float], None] | None = None,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch recent unaccepted MathOverflow open-problems questions via StackExchange API v2.3."""
    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"mo_open:{pagesize}:{max_pages}"
    cached = read_venue_cache(resolved_cache, "mathoverflow", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="stackexchange_api",
            items=cached["items"],
            error=str(cached.get("error") or ""),
        )

    wait = sleep if sleep is not None else (time.sleep if http_get is None else (lambda _s: None))
    headers = {"Accept": "application/json", "Accept-Encoding": "gzip", "User-Agent": USER_AGENT}
    items: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    for page in range(1, max(1, int(max_pages)) + 1):
        params = {
            "site": "mathoverflow",
            "tagged": "open-problems",
            "sort": "creation",
            "order": "desc",
            "pagesize": str(max(1, min(int(pagesize), 100))),
            "page": str(page),
        }
        url = f"{STACKEXCHANGE_QUESTIONS_URL}?{urllib.parse.urlencode(params)}"
        try:
            resp = _call_http(http_get, url, headers, timeout)
        except Exception as exc:
            if items:
                break
            return VenueFetchResult(status="error", backend="stackexchange_api", items=[], error=f"MO API error: {exc}")
        if resp.status != 200:
            if items:
                break
            return VenueFetchResult(
                status=_status_for_http(resp.status),
                backend="stackexchange_api",
                items=[],
                error=f"MO API HTTP {resp.status}",
            )
        try:
            payload = json.loads(resp.body)
        except json.JSONDecodeError as exc:
            if items:
                break
            return VenueFetchResult(status="error", backend="stackexchange_api", items=[], error=f"MO JSON error: {exc}")

        parsed, meta = parse_mathoverflow_questions(payload)
        for entry in parsed:
            if entry["id"] not in seen_ids:
                seen_ids.add(entry["id"])
                items.append(entry)

        if not meta["has_more"]:
            break
        if meta["quota_remaining"] is not None and meta["quota_remaining"] <= 5:
            break
        if page < max_pages and meta["backoff"] > 0:
            wait(meta["backoff"])

    write_venue_cache(
        resolved_cache,
        "mathoverflow",
        cache_key,
        {"status": "ok", "backend": "stackexchange_api", "items": items, "error": ""},
    )
    return VenueFetchResult(status="ok", backend="stackexchange_api", items=items, error="")


def fetch_kourovka_status(
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    timeout: int = 20,
) -> VenueFetchResult:
    """Lookup the Kourovka Notebook live version and update date via DataCite 10.48550/arxiv.1401.0300."""
    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = f"kourovka:{KOUROVKA_DOI}"
    cached = read_venue_cache(resolved_cache, "kourovka", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend="datacite",
            items=cached["items"],
            error=str(cached.get("error") or ""),
        )

    url = f"{DATACITE_API_URL}/{KOUROVKA_DOI}"
    headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    try:
        resp = _call_http(http_get, url, headers, timeout)
    except Exception as exc:
        return VenueFetchResult(status="error", backend="datacite", items=[], error=f"Kourovka error: {exc}")
    if resp.status != 200:
        return VenueFetchResult(
            status=_status_for_http(resp.status),
            backend="datacite",
            items=[],
            error=f"Kourovka DataCite HTTP {resp.status}",
        )
    try:
        payload = json.loads(resp.body)
    except json.JSONDecodeError as exc:
        return VenueFetchResult(status="error", backend="datacite", items=[], error=f"Kourovka JSON error: {exc}")

    attrs = ((payload.get("data") or {}).get("attributes") or {}) if isinstance(payload, Mapping) else {}
    version = _clean_text(attrs.get("version"))
    updated = _valid_iso_date_prefix(attrs.get("updated")) or _datacite_date(attrs)
    title = _datacite_title(attrs) or "Unsolved Problems in Group Theory. The Kourovka Notebook"
    item = {
        "doi": KOUROVKA_DOI,
        "version": version,
        "updated": updated,
        "title": title,
        "url": "https://arxiv.org/abs/1401.0300",
    }
    write_venue_cache(
        resolved_cache,
        "kourovka",
        cache_key,
        {"status": "ok", "backend": "datacite", "items": [item], "error": ""},
    )
    return VenueFetchResult(status="ok", backend="datacite", items=[item], error="")


def fetch_erdos_problems_yaml(
    *,
    http_get: HttpCallable | None = None,
    gh_runner: Callable[..., Any] = subprocess.run,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch teorth/erdosproblems data/problems.yaml with automatic gh api fallback on HTTP 429/error."""
    headers = {"User-Agent": USER_AGENT}
    raw_error = ""
    raw_rate_limited = False
    try:
        resp = _call_http(http_get, ERDOS_PROBLEMS_RAW_URL, headers, timeout)
        if resp.status == 200 and resp.body.strip():
            return VenueFetchResult(
                status="ok",
                backend="raw_github",
                items=[{"yaml": resp.body}],
                error="",
            )
        raw_rate_limited = resp.status == 429
        raw_error = f"raw.githubusercontent.com HTTP {resp.status}"
    except Exception as exc:
        raw_error = f"raw.githubusercontent.com error: {exc}"

    try:
        proc = gh_runner(
            [
                "gh",
                "api",
                ERDOS_PROBLEMS_GH_PATH,
                "-H",
                "Accept: application/vnd.github.raw+json",
            ],
            check=True,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        text = str(proc.stdout or "")
        stripped = text.lstrip()
        if stripped.startswith("{"):
            try:
                obj = json.loads(text)
                if isinstance(obj, dict) and obj.get("encoding") == "base64" and obj.get("content"):
                    text = base64.b64decode(obj["content"]).decode("utf-8", errors="replace")
            except Exception:
                pass
        if text.strip():
            return VenueFetchResult(
                status="fallback_ok",
                backend="gh_api",
                items=[{"yaml": text}],
                error=raw_error,
            )
        return VenueFetchResult(
            status="rate_limited" if raw_rate_limited else "error",
            backend="gh_api",
            items=[],
            error=f"{raw_error}; gh api returned empty payload",
        )
    except Exception as exc:
        return VenueFetchResult(
            status="rate_limited" if raw_rate_limited else "error",
            backend="gh_api",
            items=[],
            error=f"{raw_error}; gh api error: {exc}",
        )


FORMAL_CONJECTURES_OPEN_PRS_QUERY = """query($cursor: String) {
  repository(owner: "google-deepmind", name: "formal-conjectures") {
    pullRequests(states: OPEN, first: 50, orderBy: {field: UPDATED_AT, direction: DESC}, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        title
        url
        updatedAt
        createdAt
        files(first: 20) {
          nodes { path }
        }
      }
    }
  }
}"""

_FC_PR_NOISE_PREFIX_RE = re.compile(
    r"^\s*(?:chore|ci|docs|style|refactor|build|test)\s*(?:\([^)]*\))?\s*:",
    re.I,
)


def parse_formal_conjectures_open_prs(
    pages: Sequence[Mapping[str, Any]],
    *,
    max_problem_files: int = 10,
) -> list[dict[str, Any]]:
    """Normalize GraphQL pages of open google-deepmind/formal-conjectures PRs for drift matching."""
    seen: set[int] = set()
    items: list[dict[str, Any]] = []
    for page in pages:
        if not isinstance(page, Mapping):
            continue
        repo = (page.get("data") or {}).get("repository") if isinstance(page.get("data"), Mapping) else None
        prs = (repo or {}).get("pullRequests") if isinstance(repo, Mapping) else None
        nodes = (prs or {}).get("nodes") if isinstance(prs, Mapping) else None
        if not isinstance(nodes, list):
            continue
        for node in nodes:
            if not isinstance(node, Mapping):
                continue
            raw_num = node.get("number")
            if raw_num is None:
                continue
            try:
                num = int(raw_num)
            except (TypeError, ValueError):
                continue
            if num in seen:
                continue
            title = _clean_text(node.get("title"))
            url = str(node.get("url") or "").strip()
            if not title or not url:
                continue
            if _FC_PR_NOISE_PREFIX_RE.match(title):
                continue
            files_obj = node.get("files") if isinstance(node.get("files"), Mapping) else {}
            file_nodes = files_obj.get("nodes") if isinstance(files_obj, Mapping) else []
            paths = [
                str(fn.get("path") or "").strip()
                for fn in (file_nodes or ())
                if isinstance(fn, Mapping) and str(fn.get("path") or "").strip().startswith("FormalConjectures/")
            ]
            if not paths or len(paths) > max_problem_files:
                continue
            date = _valid_iso_date_prefix(node.get("updatedAt")) or _valid_iso_date_prefix(node.get("createdAt"))
            if not date:
                continue
            seen.add(num)
            items.append(
                {
                    "number": num,
                    "title": title,
                    "url": url,
                    "date": date,
                    "paths": paths,
                }
            )
    return items


def fetch_formal_conjectures_open_prs(
    *,
    gh_runner: Callable[..., Any] | None = None,
    token: str | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    max_pages: int = 8,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch recent open PRs from google-deepmind/formal-conjectures with a 24h cache."""
    resolved_cache = _resolve_cache_dir(cache_dir, gh_runner)
    cache_key = f"fc_open_prs:graphql:pages={max_pages}"
    cached = read_venue_cache(resolved_cache, "fc_open_prs", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict) and isinstance(cached.get("items"), list):
        return VenueFetchResult(
            status=cached.get("status", "ok"),
            backend=cached.get("backend", "github_graphql"),
            items=cached["items"],
            error=str(cached.get("error") or ""),
        )

    github_token = (
        (token or "").strip()
        or os.environ.get("GITHUB_TOKEN", "").strip()
        or os.environ.get("GH_TOKEN", "").strip()
    )
    use_http = gh_runner is None and bool(github_token)
    runner = gh_runner if gh_runner is not None else subprocess.run
    pages: list[dict[str, Any]] = []
    cursor: str | None = None
    seen_cursors: set[str] = set()
    try:
        for _ in range(max(1, max_pages)):
            if use_http:
                body = {"query": FORMAL_CONJECTURES_OPEN_PRS_QUERY, "variables": {"cursor": cursor}}
                request = urllib.request.Request(
                    "https://api.github.com/graphql",
                    data=json.dumps(body).encode("utf-8"),
                    headers={
                        "Accept": "application/json",
                        "Content-Type": "application/json",
                        "User-Agent": USER_AGENT,
                    },
                    method="POST",
                )
                request.add_unredirected_header("Authorization", f"Bearer {github_token}")
                with urllib.request.urlopen(request, timeout=timeout) as response:
                    payload = json.load(response)
            else:
                cmd = ["gh", "api", "graphql", "-f", f"query={FORMAL_CONJECTURES_OPEN_PRS_QUERY}"]
                if cursor:
                    cmd += ["-f", f"cursor={cursor}"]
                try:
                    proc = runner(cmd, check=True, capture_output=True, text=True, timeout=timeout)
                except FileNotFoundError:
                    return VenueFetchResult(
                        status="error",
                        backend="github_graphql",
                        items=[],
                        error="formal-conjectures PR fetch error: gh CLI not installed and GITHUB_TOKEN/GH_TOKEN not set",
                    )
                payload = json.loads(str(proc.stdout or "{}"))
            if not isinstance(payload, dict) or payload.get("errors"):
                err = payload.get("errors") if isinstance(payload, dict) else "invalid GraphQL payload"
                raise ValueError(f"GraphQL error: {err}")
            pages.append(payload)
            page_info = payload["data"]["repository"]["pullRequests"]["pageInfo"]
            if not page_info["hasNextPage"]:
                break
            cursor = page_info.get("endCursor")
            if not isinstance(cursor, str) or not cursor or cursor in seen_cursors:
                raise ValueError("invalid or repeated GraphQL pagination cursor")
            seen_cursors.add(cursor)
    except urllib.error.HTTPError as exc:
        return VenueFetchResult(
            status=_status_for_http(exc.code),
            backend="github_graphql",
            items=[],
            error=f"formal-conjectures PR fetch error: GitHub HTTP {exc.code}",
        )
    except Exception as exc:
        error = str(exc)
        if github_token:
            error = error.replace(github_token, "[redacted]")
        return VenueFetchResult(
            status="error",
            backend="github_graphql",
            items=[],
            error=f"formal-conjectures PR fetch error: {error}",
        )

    items = parse_formal_conjectures_open_prs(pages)
    write_venue_cache(
        resolved_cache,
        "fc_open_prs",
        cache_key,
        {"status": "ok", "backend": "github_graphql", "items": items, "error": ""},
    )
    return VenueFetchResult(status="ok", backend="github_graphql", items=items, error="")


def _redact_secret(text: str, secret: str) -> str:
    return text.replace(secret, "[redacted]") if secret else text


def _is_self_github_repo(full_name: str, url: str = "") -> bool:
    norm = _clean_text(full_name).lower()
    if norm:
        owner = norm.split("/", 1)[0]
        if owner == "truth-mines" or norm.startswith(TRUTH_MINES_REPO_SLUG.lower()):
            return True
    if url and _SELF_REPO_SLUG_RE.search(url):
        return True
    return False


def parse_github_repo_search_items(payload: Mapping[str, Any]) -> list[dict[str, Any]]:
    """Parse a GitHub /search/repositories JSON payload into normalized repo metadata dicts."""
    raw_items = payload.get("items") if isinstance(payload, Mapping) else None
    if not isinstance(raw_items, list):
        return []
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for item in raw_items:
        if not isinstance(item, Mapping):
            continue
        if bool(item.get("fork")) or bool(item.get("archived")):
            continue
        name = _clean_text(item.get("name"))
        full_name = _clean_text(item.get("full_name"))
        if not full_name:
            owner_obj = item.get("owner")
            owner_login = _clean_text(owner_obj.get("login")) if isinstance(owner_obj, Mapping) else ""
            if owner_login and name:
                full_name = f"{owner_login}/{name}"
        if not full_name:
            continue
        if not name:
            name = full_name.rsplit("/", 1)[-1]
        url = _clean_text(item.get("html_url")) or (f"https://github.com/{full_name}" if "/" in full_name else "")
        if not url:
            continue
        if _is_self_github_repo(full_name, url):
            continue
        key = full_name.lower()
        if key in seen:
            continue
        seen.add(key)
        description = _clean_text(item.get("description"))
        raw_topics = item.get("topics")
        topics = (
            [_clean_text(t) for t in raw_topics if _clean_text(t)]
            if isinstance(raw_topics, (list, tuple))
            else []
        )
        date = _valid_iso_date_prefix(item.get("pushed_at")) or _valid_iso_date_prefix(item.get("updated_at"))
        raw_stars = item.get("stargazers_count")
        if raw_stars is None:
            raw_stars = item.get("stars")
        try:
            stars = max(0, int(raw_stars or 0))
        except (TypeError, ValueError):
            stars = 0
        out.append(
            {
                "full_name": full_name,
                "name": name,
                "url": url,
                "description": description,
                "topics": topics,
                "date": date,
                "stars": stars,
            }
        )
    return out


def _match_github_repos_to_queries(
    repos: Sequence[Mapping[str, Any]],
    queries: Sequence[tuple[str, str]],
    *,
    checked_at: str,
) -> list[dict[str, Any]]:
    compiled = [(problem_id, _compile_local_query(query)) for problem_id, query in dict.fromkeys(queries) if query]
    if not compiled or not repos:
        return []
    items: list[dict[str, Any]] = []
    for repo in repos:
        if not isinstance(repo, Mapping):
            continue
        full_name = _clean_text(repo.get("full_name"))
        name = _clean_text(repo.get("name"))
        url = _clean_text(repo.get("url"))
        if not full_name or not url:
            continue
        description = _clean_text(repo.get("description"))
        raw_topics = repo.get("topics")
        topics = (
            [_clean_text(t) for t in raw_topics if _clean_text(t)]
            if isinstance(raw_topics, (list, tuple))
            else []
        )
        topic_text = " ".join(topics)
        slug_words = re.sub(r"[-_/]+", " ", full_name)
        topic_words = re.sub(r"[-_]+", " ", topic_text)
        haystack = _fold_title_text(
            " ".join(part for part in (full_name, name, slug_words, description, topic_text, topic_words) if part)
        )
        title = f"{full_name}: {description}" if description else full_name
        date = _valid_iso_date_prefix(repo.get("date"))
        for problem_id in dict.fromkeys(pid for pid, query in compiled if query.matches_text(haystack)):
            items.append(
                {
                    "problem_id": problem_id,
                    "venue": "github_repo",
                    "title": title,
                    "url": url,
                    "date": date,
                    "checked_at": checked_at,
                }
            )
    return items


def _github_http_status(resp: HttpResponse) -> VenueStatus:
    remaining = next(
        (str(v).strip() for k, v in resp.headers.items() if k.lower() == "x-ratelimit-remaining"),
        "",
    )
    if resp.status == 403 and (remaining == "0" or "rate limit" in resp.body.lower()):
        return "rate_limited"
    return _status_for_http(resp.status)


def _github_http_get(
    url: str,
    headers: Mapping[str, str],
    *,
    token: str,
    http_get: HttpCallable | None,
    timeout: int,
) -> HttpResponse:
    if http_get is not None:
        req_headers = dict(headers)
        if token:
            req_headers["Authorization"] = f"Bearer {token}"
        return _call_http(http_get, url, req_headers, timeout)

    req = urllib.request.Request(url, headers=dict(headers))
    if token:
        req.add_unredirected_header("Authorization", f"Bearer {token}")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read()
            raw_headers = getattr(resp, "headers", None)
            resp_headers = {k.lower(): v for k, v in raw_headers.items()} if raw_headers is not None else {}
            if resp_headers.get("content-encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            return HttpResponse(
                status=int(getattr(resp, "status", 200)),
                body=raw.decode("utf-8", errors="replace"),
                headers=resp_headers,
            )
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in (exc.headers.items() if exc.headers else ())}
        body = ""
        try:
            raw = exc.read()
            if raw:
                if resp_headers.get("content-encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
                    raw = gzip.decompress(raw)
                body = raw.decode("utf-8", errors="replace")
        except Exception:
            body = ""
        return HttpResponse(status=int(exc.code), body=body, headers=resp_headers)
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise RuntimeError(f"network error ({type(exc).__name__}): {exc}") from exc


def _fetch_github_search_page(
    params: Mapping[str, str],
    *,
    github_token: str,
    http_get: HttpCallable | None,
    gh_runner: Callable[..., Any] | None,
    timeout: int,
) -> tuple[dict[str, Any] | None, VenueStatus, str]:
    query_string = urllib.parse.urlencode(params)
    use_http = http_get is not None or (gh_runner is None and bool(github_token))
    if use_http:
        url = f"{GITHUB_SEARCH_REPOS_URL}?{query_string}"
        headers = {
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": USER_AGENT,
        }
        try:
            resp = _github_http_get(url, headers, token=github_token, http_get=http_get, timeout=timeout)
        except Exception as exc:
            err = _redact_secret(str(exc), github_token)
            return None, "error", f"GitHub repo drift fetch error: {err}"
        if resp.status != 200:
            return None, _github_http_status(resp), f"GitHub repo drift fetch error: GitHub HTTP {resp.status}"
        try:
            payload = json.loads(resp.body)
        except json.JSONDecodeError as exc:
            return None, "error", f"GitHub repo drift fetch error: JSON decode error ({exc})"
    else:
        runner = gh_runner if gh_runner is not None else subprocess.run
        cmd = [
            "gh",
            "api",
            f"{GITHUB_SEARCH_REPOS_GH_PATH}?{query_string}",
            "-H",
            "Accept: application/vnd.github+json",
            "-H",
            "X-GitHub-Api-Version: 2022-11-28",
        ]
        try:
            proc = runner(cmd, check=True, capture_output=True, text=True, timeout=timeout)
        except FileNotFoundError:
            return (
                None,
                "error",
                "GitHub repo drift fetch error: gh CLI not installed and GITHUB_TOKEN/GH_TOKEN not set",
            )
        except subprocess.CalledProcessError as exc:
            detail = _clean_text(exc.stderr or exc.stdout or str(exc))
            redacted = _redact_secret(detail, github_token)
            lowered = redacted.lower()
            status: VenueStatus = "rate_limited" if ("429" in lowered or "rate limit" in lowered) else "error"
            return None, status, f"GitHub repo drift fetch error: {redacted}"
        except Exception as exc:
            err = _redact_secret(str(exc), github_token)
            return None, "error", f"GitHub repo drift fetch error: {err}"
        try:
            payload = json.loads(str(proc.stdout or "{}"))
        except json.JSONDecodeError as exc:
            return None, "error", f"GitHub repo drift fetch error: JSON decode error ({exc})"

    if not isinstance(payload, dict) or not isinstance(payload.get("items"), list):
        return None, "error", "GitHub repo drift fetch error: response missing items list"
    return payload, "ok", ""


def fetch_github_repo_drift_feed(
    queries: Sequence[tuple[str, str]],
    *,
    since_date: str = "",
    search_queries: Sequence[str] = DEFAULT_GITHUB_REPO_DRIFT_QUERIES,
    http_get: HttpCallable | None = None,
    gh_runner: Callable[..., Any] | None = None,
    token: str | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    max_pages: int = 2,
    per_page: int = 100,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch recent math/formalization GitHub repos once, cache 24h, and match all curated watch queries locally."""
    deduped_queries = tuple((pid, q) for pid, q in dict.fromkeys(queries) if _clean_text(pid) and _clean_text(q))
    if not deduped_queries:
        return VenueFetchResult(status="ok", backend="github_search", items=[], error="", complete=True)

    active_search_queries = tuple(dict.fromkeys(_clean_text(q) for q in search_queries if _clean_text(q)))
    if not active_search_queries:
        return VenueFetchResult(
            status="ok",
            backend="github_search",
            items=[],
            error="",
            fetched_at=_utc_now_iso(),
            complete=True,
        )

    effective_since = _valid_iso_date_prefix(since_date)
    if not effective_since:
        effective_since = (
            datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(days=GITHUB_REPO_DRIFT_WINDOW_DAYS)
        ).date().isoformat()
    bounded_max_pages = max(1, int(max_pages))
    bounded_per_page = max(1, min(int(per_page), 100))

    resolved_cache = _resolve_cache_dir(cache_dir, http_get or gh_runner)
    cache_key = (
        f"github_repo_drift:{effective_since}:{bounded_max_pages}:{bounded_per_page}:"
        f"{'|'.join(active_search_queries)}"
    )
    cached = read_venue_cache(resolved_cache, "github_repo_drift", cache_key, CACHE_TTL_24H)
    if isinstance(cached, dict):
        cached_repos = cached.get("repos")
        if isinstance(cached_repos, list) and cached_repos and bool(cached.get("complete", True)):
            fetched_at = str(cached.get("_fetched_at") or "")
            matched = _match_github_repos_to_queries(cached_repos, deduped_queries, checked_at=fetched_at)
            return VenueFetchResult(
                status=cached.get("status", "ok"),
                backend=str(cached.get("backend") or "github_search"),
                items=matched,
                error=str(cached.get("error") or ""),
                fetched_at=fetched_at,
                complete=True,
            )

    if token is not None:
        github_token = token.strip()
    else:
        github_token = (
            os.environ.get("GITHUB_TOKEN", "").strip()
            or os.environ.get("GH_TOKEN", "").strip()
        )

    repos_by_key: dict[str, dict[str, Any]] = {}
    fetched_at = ""
    for base_query in active_search_queries:
        scoped_query = (
            f"{base_query} pushed:>={effective_since}"
            if effective_since and "pushed:" not in base_query.lower()
            else base_query
        )
        for page in range(1, bounded_max_pages + 1):
            params = {
                "q": scoped_query,
                "sort": "updated",
                "order": "desc",
                "per_page": str(bounded_per_page),
                "page": str(page),
            }
            payload, page_status, page_error = _fetch_github_search_page(
                params,
                github_token=github_token,
                http_get=http_get,
                gh_runner=gh_runner,
                timeout=timeout,
            )
            if payload is None or page_status != "ok":
                matched_so_far = _match_github_repos_to_queries(
                    list(repos_by_key.values()),
                    deduped_queries,
                    checked_at=fetched_at,
                )
                return VenueFetchResult(
                    status=page_status,
                    backend="github_search",
                    items=matched_so_far,
                    error=page_error,
                    fetched_at=fetched_at,
                    complete=False,
                )

            fetched_at = fetched_at or _utc_now_iso()
            for repo in parse_github_repo_search_items(payload):
                key = repo["full_name"].lower()
                existing = repos_by_key.get(key)
                if existing is None or repo["date"] > existing["date"]:
                    repos_by_key[key] = repo

            raw_items = payload.get("items") or []
            total_count = payload.get("total_count")
            if len(raw_items) < bounded_per_page:
                break
            if isinstance(total_count, int) and page * bounded_per_page >= total_count:
                break

    repos = list(repos_by_key.values())
    fetched_at = fetched_at or _utc_now_iso()
    if repos:
        write_venue_cache(
            resolved_cache,
            "github_repo_drift",
            cache_key,
            {
                "status": "ok",
                "backend": "github_search",
                "repos": repos,
                "error": "",
                "complete": True,
                "_fetched_at": fetched_at,
            },
        )
    matched = _match_github_repos_to_queries(repos, deduped_queries, checked_at=fetched_at)
    return VenueFetchResult(
        status="ok",
        backend="github_search",
        items=matched,
        error="",
        fetched_at=fetched_at,
        complete=True,
    )


_ISITSOLVED_BASE_URL = "https://isitsolved.com"
_ISITSOLVED_ACTIVE_STATUSES = frozenset({"verified", "proved", "disproved", "claimed", "disputed"})
_ISITSOLVED_ACTIVE_SOLVED = frozenset({"YES", "CLAIMED", "DISPUTED"})
_MD_LINK_RE = re.compile(r"(?<!!)\[([^\]]+)\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
_MD_IMAGE_RE = re.compile(r"!\[[^\]]*\]\([^)]*\)")
_HTML_ANCHOR_HREF_RE = re.compile(r"<a\b[^>]*\bhref=[\"']([^\"']+)[\"']", re.I)
_HTML_STRONG_RE = re.compile(r"<strong\b[^>]*>(.*?)</strong>", re.I | re.S)
_HTML_TAG_RE = re.compile(r"<[^>]+>")
_HTML_TD_BLOCK_RE = re.compile(r"<td\b[^>]*>.*?</td>", re.I | re.S)
_MD_TABLE_SEP_RE = re.compile(r"^\|?(?:\s*:?-+:?\s*\|)+\s*:?-+:?\s*\|?$")
_MD_LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+")
_INLINE_ISO_DATE_RE = re.compile(r"\b(20\d{2}-\d{2}-\d{2})\b")
_MINER_ASSET_EXTENSIONS = (".png", ".svg", ".jpg", ".jpeg", ".gif", ".webp", ".ico")


def _clean_miner_markdown(raw: str) -> str:
    text = _MD_IMAGE_RE.sub(" ", raw)
    text = _HTML_TAG_RE.sub(" ", text)
    text = html.unescape(text)
    text = _MD_LINK_RE.sub(r"\1", text)
    text = re.sub(r"^\s*#+\s*", "", text)
    text = _MD_LIST_ITEM_RE.sub("", text)
    text = text.replace("**", "").replace("__", "").replace("`", "")
    text = re.sub(r"(?<!\w)\*|\*(?!\w)", "", text)
    text = text.strip().strip("|")
    return _clean_text(text)


def _split_miner_markdown_entries(markdown_text: str) -> list[str]:
    lines = str(markdown_text or "").splitlines()
    blocks: list[str] = []
    para_buf: list[str] = []
    list_buf: list[str] = []
    td_buf: list[str] | None = None
    in_fence = False
    fence_marker = ""

    def flush() -> None:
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
            flush()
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
            flush()
            matches = _HTML_TD_BLOCK_RE.findall(line)
            if matches:
                blocks.extend(matches)
            else:
                td_buf = [line]
            idx += 1
            continue

        if re.fullmatch(r"</?(?:table|thead|tbody|tr|th|p|div|picture|br)\b[^>]*>", lower_stripped):
            flush()
            idx += 1
            continue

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
            blocks.append(stripped)
            idx += 1
            continue

        if stripped.startswith("#"):
            flush()
            blocks.append(stripped)
            idx += 1
            continue

        if _MD_LIST_ITEM_RE.match(line):
            flush()
            list_buf.append(stripped)
            idx += 1
            continue

        if list_buf:
            list_buf.append(stripped)
        else:
            para_buf.append(stripped)
        idx += 1

    flush()
    if td_buf:
        blocks.append("\n".join(td_buf))
    return blocks


def _resolve_miner_repo_url(raw_entry: str, repo: str, index_path: str) -> str:
    clean_index = index_path.lstrip("/")
    fallback = f"https://github.com/{repo}/blob/main/{urllib.parse.quote(clean_index, safe='/._-~')}"
    candidates: list[tuple[int, str]] = []
    for match in _MD_LINK_RE.finditer(raw_entry):
        candidates.append((match.start(), match.group(2).strip()))
    for match in _HTML_ANCHOR_HREF_RE.finditer(raw_entry):
        candidates.append((match.start(), html.unescape(match.group(1)).strip()))
    candidates.sort(key=lambda pair: pair[0])

    own_prefix = f"https://github.com/{repo.lower()}/"
    base_dir = posixpath.dirname(clean_index)
    for _, href in candidates:
        if not href or href.startswith(("#", "mailto:", "javascript:")):
            continue
        clean_href = href.split("#", 1)[0].split("?", 1)[0].lower()
        if clean_href.endswith(_MINER_ASSET_EXTENSIONS):
            continue
        if href.startswith(("http://", "https://")):
            if href.lower().startswith(own_prefix):
                return href
            continue
        suffix = ""
        path_part = href
        for sep in ("#", "?"):
            if sep in path_part:
                pos = path_part.index(sep)
                suffix = path_part[pos:] + suffix
                path_part = path_part[:pos]
        path_part = path_part.strip()
        if not path_part:
            continue
        joined = posixpath.normpath(posixpath.join(base_dir, path_part) if base_dir else path_part).lstrip("/")
        if not joined or joined == "." or joined.startswith(".."):
            continue
        kind = "blob" if "." in posixpath.basename(joined) else "tree"
        return f"https://github.com/{repo}/{kind}/main/{urllib.parse.quote(joined, safe='/._-~')}{suffix}"
    return fallback


def _extract_miner_entry_title(raw_entry: str, clean_text: str) -> str:
    strong = _HTML_STRONG_RE.search(raw_entry)
    if strong:
        strong_clean = _clean_miner_markdown(strong.group(1))
        if strong_clean:
            return strong_clean[:140]

    stripped = raw_entry.lstrip()
    if stripped.startswith("|"):
        raw_cells = [cell.strip() for cell in stripped.strip("|").split("|")]
        cells: list[str] = []
        for raw_cell in raw_cells:
            cleaned_cell = _clean_miner_markdown(raw_cell)
            if not cleaned_cell or cleaned_cell in ("—", "-", "–"):
                continue
            if not cells and re.fullmatch(r"\d+", cleaned_cell):
                continue
            cells.append(cleaned_cell)
        if len(cells) >= 2 and " " not in cells[0] and len(cells[0]) <= 60:
            return f"{cells[0]}: {cells[1]}"[:140]
        if cells:
            return cells[0][:140]
    return clean_text[:140]


def parse_isitsolved_status_md(markdown_text: str) -> list[dict[str, str]]:
    """Parse isitsolved.com/status.md registry rows that carry active solved/claimed/disputed status."""
    entries: list[dict[str, str]] = []
    seen_urls: set[str] = set()
    for raw_line in str(markdown_text or "").splitlines():
        line = raw_line.strip()
        if not line.startswith("|") or _MD_TABLE_SEP_RE.match(line):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) < 4:
            continue
        link_match = _MD_LINK_RE.search(cells[0])
        if not link_match:
            continue
        problem_title = _clean_miner_markdown(link_match.group(1))
        href = link_match.group(2).strip()
        if href.startswith("/"):
            href = f"{_ISITSOLVED_BASE_URL}{href}"
        if not problem_title or not href.startswith(("http://", "https://")) or href in seen_urls:
            continue
        solved_val = _clean_text(cells[1]).upper()
        status_val = _clean_text(cells[2]).lower()
        if status_val not in _ISITSOLVED_ACTIVE_STATUSES and solved_val not in _ISITSOLVED_ACTIVE_SOLVED:
            continue
        checked_date = _valid_iso_date_prefix(cells[3])
        status_label = status_val or solved_val.lower()
        seen_urls.add(href)
        entries.append(
            {
                "source": "isitsolved.com",
                "title": f"isitsolved ({status_label}): {problem_title}",
                "url": href,
                "date": checked_date,
                "text": f"{problem_title} {status_label}",
            }
        )
    return entries


def parse_live_miner_index(
    markdown_text: str,
    repo: str,
    index_path: str = "README.md",
) -> list[dict[str, str]]:
    """Parse a watched live-miner repository markdown index into structured drift candidate entries."""
    clean_repo = _clean_text(repo)
    clean_path = _clean_text(index_path).lstrip("/") or "README.md"
    if not clean_repo or _is_self_github_repo(clean_repo):
        return []
    entries: list[dict[str, str]] = []
    for raw_block in _split_miner_markdown_entries(markdown_text):
        clean_text = _clean_miner_markdown(raw_block)
        if not clean_text:
            continue
        url = _resolve_miner_repo_url(raw_block, clean_repo, clean_path)
        entry_title = _extract_miner_entry_title(raw_block, clean_text)
        date_match = _INLINE_ISO_DATE_RE.search(clean_text)
        explicit_date = _valid_iso_date_prefix(date_match.group(1)) if date_match else ""
        entries.append(
            {
                "source": clean_repo,
                "title": f"{clean_repo}: {entry_title}",
                "url": url,
                "date": explicit_date,
                "text": clean_text,
            }
        )
    return entries


def _match_live_miner_entries_to_queries(
    entries: Sequence[Mapping[str, Any]],
    queries: Sequence[tuple[str, str]],
    *,
    checked_at: str,
) -> list[dict[str, Any]]:
    compiled = [(problem_id, _compile_local_query(query)) for problem_id, query in dict.fromkeys(queries) if query]
    if not compiled or not entries:
        return []
    fallback_date = _valid_iso_date_prefix(checked_at)
    items: list[dict[str, Any]] = []
    seen_pairs: set[tuple[str, str, str]] = set()
    for entry in entries:
        if not isinstance(entry, Mapping):
            continue
        url = _clean_text(entry.get("url"))
        title = _clean_text(entry.get("title")) or url
        text = _clean_text(entry.get("text"))
        if not url or not text:
            continue
        folded_text = _fold_title_text(text)
        entry_date = _valid_iso_date_prefix(entry.get("date")) or fallback_date
        for problem_id in dict.fromkeys(pid for pid, query in compiled if query.matches_text(folded_text)):
            dedupe = (problem_id, url, title)
            if dedupe in seen_pairs:
                continue
            seen_pairs.add(dedupe)
            items.append(
                {
                    "problem_id": problem_id,
                    "venue": "live_miners",
                    "title": title,
                    "url": url,
                    "date": entry_date,
                    "checked_at": checked_at,
                }
            )
    return items


def fetch_live_miners_drift_feed(
    queries: Sequence[tuple[str, str]],
    *,
    http_get: HttpCallable | None = None,
    cache_dir: Path | None | object = _DEFAULT_CACHE,
    watched_repos: Sequence[tuple[str, str]] = WATCHED_MINER_REPOS,
    status_url: str = ISITSOLVED_STATUS_URL,
    timeout: int = 20,
) -> VenueFetchResult:
    """Fetch watched live-miner indexes and isitsolved.com/status.md once (2h cache) and match watch queries locally."""
    deduped_queries = tuple((pid, q) for pid, q in dict.fromkeys(queries) if _clean_text(pid) and _clean_text(q))
    if not deduped_queries:
        return VenueFetchResult(status="ok", backend="live_miners", items=[], error="", complete=True)

    active_repos = tuple(
        dict.fromkeys(
            (_clean_text(repo), _clean_text(path).lstrip("/"))
            for repo, path in watched_repos
            if _clean_text(repo) and _clean_text(path) and not _is_self_github_repo(_clean_text(repo))
        )
    )
    clean_status_url = _clean_text(status_url)
    if not active_repos and not clean_status_url:
        return VenueFetchResult(
            status="ok",
            backend="live_miners",
            items=[],
            error="",
            fetched_at=_utc_now_iso(),
            complete=True,
        )

    resolved_cache = _resolve_cache_dir(cache_dir, http_get)
    cache_key = (
        f"live_miners:{clean_status_url}|"
        f"{'|'.join(f'{repo}/{path}' for repo, path in active_repos)}"
    )
    cached = read_venue_cache(resolved_cache, "live_miners_drift", cache_key, CACHE_TTL_2H)
    if isinstance(cached, dict):
        cached_entries = cached.get("entries")
        if isinstance(cached_entries, list) and cached_entries and bool(cached.get("complete", True)):
            fetched_at = str(cached.get("_fetched_at") or "")
            matched = _match_live_miner_entries_to_queries(cached_entries, deduped_queries, checked_at=fetched_at)
            return VenueFetchResult(
                status=cached.get("status", "ok"),
                backend=str(cached.get("backend") or "live_miners"),
                items=matched,
                error=str(cached.get("error") or ""),
                fetched_at=fetched_at,
                complete=True,
            )

    headers = {"User-Agent": USER_AGENT}
    entries: list[dict[str, str]] = []
    errors: list[str] = []
    any_rate_limited = False
    fetched_at = ""

    if clean_status_url:
        try:
            resp = _call_http(http_get, clean_status_url, headers, timeout)
        except Exception as exc:
            errors.append(f"isitsolved status error: {exc}")
        else:
            if resp.status == 200:
                fetched_at = fetched_at or _utc_now_iso()
                entries.extend(parse_isitsolved_status_md(resp.body))
            else:
                if resp.status == 429:
                    any_rate_limited = True
                errors.append(f"isitsolved status HTTP {resp.status}")

    for repo, index_path in active_repos:
        raw_url = f"https://raw.githubusercontent.com/{repo}/main/{urllib.parse.quote(index_path, safe='/._-~')}"
        try:
            resp = _call_http(http_get, raw_url, headers, timeout)
        except Exception as exc:
            errors.append(f"{repo}/{index_path} error: {exc}")
            continue
        if resp.status != 200:
            if resp.status == 429:
                any_rate_limited = True
            errors.append(f"{repo}/{index_path} HTTP {resp.status}")
            continue
        fetched_at = fetched_at or _utc_now_iso()
        entries.extend(parse_live_miner_index(resp.body, repo, index_path))

    if errors:
        matched_so_far = _match_live_miner_entries_to_queries(entries, deduped_queries, checked_at=fetched_at)
        status: VenueStatus = "rate_limited" if any_rate_limited else "error"
        return VenueFetchResult(
            status=status,
            backend="live_miners",
            items=matched_so_far,
            error="; ".join(errors),
            fetched_at=fetched_at,
            complete=False,
        )

    fetched_at = fetched_at or _utc_now_iso()
    if entries:
        write_venue_cache(
            resolved_cache,
            "live_miners_drift",
            cache_key,
            {
                "status": "ok",
                "backend": "live_miners",
                "entries": entries,
                "error": "",
                "complete": True,
                "_fetched_at": fetched_at,
            },
        )
    matched = _match_live_miner_entries_to_queries(entries, deduped_queries, checked_at=fetched_at)
    return VenueFetchResult(
        status="ok",
        backend="live_miners",
        items=matched,
        error="",
        fetched_at=fetched_at,
        complete=True,
    )
