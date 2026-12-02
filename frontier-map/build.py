"""Build the outside frontier map from the public places it watches.

Usage, from the repository root:

    python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --external-targets --mentions --drift --sources

The map watches five places, and every figure it writes belongs to one of them.

1. The problem collection google-deepmind/formal-conjectures. The builder keeps a clone in --cache,
   indexes every tagged statement at the newest commit and at the last commit before the window,
   and writes what changed: snapshot.csv, totals.csv, areas.csv, flips.csv. With --pull-requests it
   counts, for each area, the pull requests opened in the window whose title names the area. With
   --targets it reads every open pull request with the files it touches and writes targets.csv:
   each open statement with the number of open pull requests aimed at its file, open issues,
   external overrides, and local_status overlay. With --external-targets it also tracks
   non-Formal-Conjectures collections from lefttosolve2/open-math-agents (extra.json, extra2.json,
   curated.json, stackexchange.json, statements.json, placeholders.json, elsewhere_cleared.json),
   AIM Problem Lists, live MathOverflow open-problems, HexagonMath, Kourovka edition status, and
   recent arXiv open problems across all 30 non-GM/non-HO math.* categories via OAI-PMH (with
   DataCite fallback), and writes collections.csv and external-targets.csv.
2. New Lean repositories on GitHub. With --repositories N it lists the N repositories created in
   the window that have the most stars, and marks copies of other repositories and software.
3. Registries of solved problems. With --sources it asks GitHub and the Palomar registry how
   much they hold.
4. Curated flagship inner frontiers, local exclusions/claims, and 30-field coverage. The builder
   validates famous-frontiers.csv and excluded-and-claims.csv, writes data/famous-frontiers.csv,
   data/excluded-and-claims.csv, and data/landscape.csv (coverage and blind spots across all 30
   canonical math.* fields), overlays local_status on targets.csv, external-targets.csv, and
   data/famous-frontiers.csv, and checks local mentions/flips signals. With --drift it checks
   OpenAlex (with Crossref fallback), DataCite/arXiv, Zenodo, and HexagonMath for works strictly
   newer than each frontier's latest_date.
5. This library's own questions. The builder reads them from the Lean sources and writes
   ours.csv. With --mentions it searches public venues for their `search_keys` (optionally capped
   per run with --mentions-limit) and writes mentions.csv and mention-coverage.csv.

sources.csv gives headline figures and explicit venue health rows. missed-cases.csv lists events
that this project once failed to notice; the builder writes recall results to recall.csv.
"""
import argparse
import collections
import csv
import datetime
import http.client
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from frontiers import (
    EXCLUDED_CLAIMS_FIELDS,
    FAMOUS_DATA_FIELDS,
    build_local_status_index,
    check_frontiers_drift,
    load_excluded_and_claims,
    load_famous_frontiers,
    lookup_local_status,
    overlay_local_status_on_csv,
    write_excluded_and_claims_csv,
    write_famous_frontiers_csv,
)
from landscape import (
    LANDSCAPE_FIELDS,
    build_landscape_rows,
    count_hexagon_works_by_field,
    write_landscape_csv,
)
from venues import (
    AIMPL_COLLECTION,
    AIMPL_SOURCE_REGISTRY,
    ALL_MATH_ARXIV_CATEGORIES,
    ARXIV_COLLECTION,
    ARXIV_MAX_ENTRIES,
    ARXIV_OPEN_PROBLEM_RE,
    ARXIV_SOLVED_OR_SURVEY_ABSTRACT_RE,
    ARXIV_SOLVED_OR_SURVEY_TITLE_RE,
    ARXIV_SOURCE_REGISTRY,
    ARXIV_STILL_OPEN_RE,
    ARXIV_WINDOW_DAYS,
    HEXAGON_COLLECTION,
    HEXAGON_SOURCE_REGISTRY,
    LIVE_MO_COLLECTION,
    LIVE_MO_SOURCE_REGISTRY,
    VenueFetchResult,
    arxiv_poses_open_problem,
    fetch_aimpl_lists,
    fetch_arxiv_recent_open_problems,
    fetch_erdos_problems_yaml,
    fetch_hexagon_works,
    fetch_kourovka_status,
    fetch_mathoverflow_open_problems,
    normalize_arxiv_math_category,
)

UPSTREAM = "https://github.com/google-deepmind/formal-conjectures"
OPEN, SOLVED = "research open", "research solved"
ROOT = Path(__file__).resolve().parents[1]
FAMOUS_CURATED_PATH = HERE / "famous-frontiers.csv"
EXCLUDED_CLAIMS_PATH = HERE / "excluded-and-claims.csv"
QUESTION = re.compile(r'(?:/--(?P<doc>(?:(?!-/).)*)-/\s*)?@\[(?P<attributes>[^\]]*\bopen_question\b[^\]]*)\]\s*'
                      r'(?:def|abbrev)\s+(?P<name>[^\s:]+)\s*:\s*Prop\b', re.S)
REGISTRY = "lefttosolve2/open-math-agents"
OMA_UPSTREAM = f"https://github.com/{REGISTRY}.git"
OMA_SPARSE_PATHS = (
    "/data/extra.json",
    "/data/extra2.json",
    "/data/statements.json",
    "/data/placeholders.json",
    "/data/elsewhere_cleared.json",
    "/data/settled_elsewhere.json",
    "/data/settled_elsewhere/",
    "/data/status_overrides.json",
    "/data/sources/curated.json",
    "/data/sources/stackexchange.json",
)
PALOMAR_HOST = "data.palomar-registry.org"
PALOMAR_RESULTS_PATH = "/api/v1/results"
PALOMAR = f"https://{PALOMAR_HOST}{PALOMAR_RESULTS_PATH}?q=frontier-map-count-only"
ERDOS_PROBLEMS_URL = "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"
ERDOS_SETTLED_PREFIXES = (
    "proved",
    "disproved",
    "solved",
    "not provable",
    "not disprovable",
    "independent",
)
STATUS_PRIORITY = {"solved": 3, "claimed": 2, "placeholder": 1}
MIRROR = re.compile(r"\bmirror of\b|\bcopy of\b|\bextracted from\b|\bpreserved exactly\b|\bas released on\b"
                    r"|[’']s claimed proof\b", re.I)
SOFTWARE = re.compile(r"\bcompiler\b|\bCPython\b|\bgenerate .* code\b|\btranslate \w+ functions\b"
                      r"|\b(?:programming|small) language\b", re.I)
MENTION_FIELDS = ("key", "where", "title", "date", "link", "venue", "checked_at")
COVERAGE_FIELDS = ("key", "venue", "status", "checked_at")
TARGET_BASE_FIELDS = ("declaration", "area", "path", "new", "open_pull_requests", "open_issues", "oma_override")
TARGET_FIELDS = TARGET_BASE_FIELDS + ("local_status",)
EXTERNAL_TARGET_BASE_FIELDS = ("id", "collection", "title", "area", "url", "oma_override", "source_registry")
EXTERNAL_TARGET_FIELDS = EXTERNAL_TARGET_BASE_FIELDS + ("local_status",)
COLLECTION_FIELDS = ("collection", "registry", "formalized", "open_count", "claimed_or_solved", "unflagged_open", "link")
DEFAULT_STACKEXCHANGE_LIMIT = 200
DEFAULT_MATHSE_LIMIT = 100
EXTRA2_ARXIV_LIMIT = 300
HEXAGON_OPEN_LIMIT = 100
OMA_OEIS_COLLECTION = "OEIS conjectures (not formalized)"
OMA_EXTRA2_ARXIV_COLLECTION = "arXiv abstracts (not formalized)"
MATHSE_TOP_COLLECTION = "Math.SE (top open)"
OMA_OPEN_PR_MAX_PAGES = 10
ARXIV_API_URL = "https://export.arxiv.org/api/query"
ARXIV_CATEGORIES = tuple(ALL_MATH_ARXIV_CATEGORIES.keys())
ARXIV_MAX_RESULTS_PER_CATEGORY = 150
ARXIV_REQUEST_PAUSE = 3.1  # arXiv API ToU: at most one request every 3 seconds
ARXIV_RETRY_WAIT = 5.0
ARXIV_ATOM_NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "arxiv": "http://arxiv.org/schemas/atom",
}
PALOMAR_ARXIV_ID_RE = re.compile(r"\barxiv\s*[:._/-]\s*(\d{4}\.\d{4,5})(?!\d)", re.I)
COLLECTION_LINKS = {
    "google-deepmind/formal-conjectures": UPSTREAM,
    "Erdős Problems (not formalized)": "https://www.erdosproblems.com",
    "Open Problem Garden": "https://www.openproblemgarden.org",
    "Wikipedia list (not formalized)": "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics",
    "Wikipedia (not formalized)": "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics",
    "MathOverflow (top open)": "https://mathoverflow.net/questions/tagged/open-problems",
    "MathOverflow (not formalized)": "https://mathoverflow.net/questions/tagged/open-problems",
    LIVE_MO_COLLECTION: "https://mathoverflow.net/questions/tagged/open-problems",
    MATHSE_TOP_COLLECTION: "https://math.stackexchange.com/questions/tagged/open-problems",
    "Mathematics Stack Exchange (not formalized)": "https://math.stackexchange.com/questions/tagged/open-problems",
    OMA_OEIS_COLLECTION: "https://oeis.org",
    OMA_EXTRA2_ARXIV_COLLECTION: "https://arxiv.org/list/math/recent",
    ARXIV_COLLECTION: "https://arxiv.org/list/math/recent",
    AIMPL_COLLECTION: "http://aimpl.org/",
    HEXAGON_COLLECTION: "https://hexagonmath.org",
    "Open problems of Krzysztof Burdzy": "https://sites.math.washington.edu/~burdzy/open_mathjax.php",
    "Open problems in information theory (gokhanmergen)": "https://github.com/gokhanmergen/information-theory-problems",
    "Conjectures of Luc Gillibert": "https://github.com/Gillibert/ConjecturesGillibert",
    "AI Science Tracker (Marcello Pichini)": f"https://github.com/{REGISTRY}",
    "Literature (not formalized)": f"https://github.com/{REGISTRY}",
}


def read_csv(path):
    if not path.is_file():
        return []
    with path.open(newline="", encoding="utf-8") as source:
        return list(csv.DictReader(source))


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout.strip()


def index(tool, root, out):
    subprocess.run([sys.executable, str(tool), "--root", str(root), "--category", "all", "--output", str(out)],
                   check=True, capture_output=True, text=True)
    return {r["declaration"]: r for r in map(json.loads, out.read_text(encoding="utf-8").splitlines())}


def proof_host(link):
    if not link:
        return "No link in the file"
    if "palomar-registry.org" in link:
        return "Palomar registry"
    match = re.match(r"https://github.com/([^/]+/[^/]+)", link)
    return match.group(1) if match else link.split("/")[2]


def pull_requests(area, since):
    query = f"repo:google-deepmind/formal-conjectures is:pr created:>={since} in:title {area}"
    out = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "-f", f"q={query}", "-f", "per_page=1",
                          "--jq", ".total_count"], check=True, capture_output=True, text=True).stdout
    return int(out)


def new_repositories(since, limit):
    out = subprocess.run(["gh", "api", "-X", "GET", "search/repositories", "-f", f"q=language:Lean created:>={since}",
                          "-f", "sort=stars", "-f", "order=desc", "-f", f"per_page={limit}"],
                         check=True, capture_output=True, text=True).stdout
    rows = []
    for item in json.loads(out)["items"]:
        text = re.sub(r"[,\s]+", " ", item.get("description") or "").strip()
        rows.append([item["full_name"], item["created_at"][:10], item["stargazers_count"], text[:140], kind(text)])
    return rows, json.loads(out)["total_count"]


def kind(description):
    """Mark a repository as a copy or as software only when its own description says so."""
    if MIRROR.search(description):
        return "mirror"
    if SOFTWARE.search(description):
        return "software"
    return "other"


def search_count(query):
    out = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "-f", f"q={query}", "-f", "per_page=1",
                          "--jq", ".total_count"], check=True, capture_output=True, text=True).stdout
    return int(out)


def registry_figures():
    """Ask the two registries how much they hold: [measure, source, value, since]."""
    created = subprocess.run(["gh", "api", f"repos/{REGISTRY}", "--jq", ".created_at"],
                             check=True, capture_output=True, text=True).stdout.strip()[:10]
    request = urllib.request.Request(PALOMAR, headers={"Accept": "application/json", "User-Agent": "frontier-map-builder"})
    with urllib.request.urlopen(request, timeout=30) as response:
        palomar = json.load(response)["totals"]
    return [
        ["registry_pull_requests", REGISTRY, search_count(f"repo:{REGISTRY} is:pr"), created],
        ["registry_merged", REGISTRY, search_count(f"repo:{REGISTRY} is:pr is:merged"), created],
        ["palomar_results", "Palomar registry", palomar["results"], ""],
        ["palomar_projects", "Palomar registry", palomar["projects"], ""],
    ]


def questions():
    """Read the library's named questions from the Lean sources, with whether a theorem settles each."""
    sources = {path: path.read_text(encoding="utf-8") for path in sorted((ROOT / "TruthMines").rglob("*.lean"))}
    everything = "\n".join(sources.values())
    settled_map = {}
    for m in re.finditer(r"^\s*theorem\s+\S+\s*:\s*(¬\s*)?([^\s:]+)\s*:=", everything, re.M):
        settled_map.setdefault(m.group(2), bool(m.group(1)))
    found = []
    for text in sources.values():
        for match in QUESTION.finditer(text):
            name = match["name"]
            spaces = re.findall(r"^namespace\s+(\S+)", text[:match.start()], re.M)
            statement = re.sub(r"\s+", " ", (match["doc"] or "").strip().split("\n\n")[0]).replace("`", "")
            status = "Open" if name not in settled_map else ("Refuted" if settled_map[name] else "Proved")
            keys = re.findall(r'"([^"]*)"', match["attributes"].split("search_keys", 1)[1]) if "search_keys" in match["attributes"] else []
            found.append({"question": ".".join(spaces[-1:] + [name]), "statement": statement, "in_library": status, "keys": keys})
    return sorted(found, key=lambda q: q["question"])


PULL_REQUESTS = """query($cursor: String) { repository(owner: "google-deepmind", name: "formal-conjectures") {
  pullRequests(states: OPEN, first: 50, after: $cursor) { pageInfo { hasNextPage endCursor }
    nodes { number files(first: 100) { nodes { path } } } } } }"""

OPEN_ISSUES = """query($cursor: String) { repository(owner: "google-deepmind", name: "formal-conjectures") {
  issues(states: OPEN, first: 100, after: $cursor) { pageInfo { hasNextPage endCursor }
    nodes { number title url state body } } } }"""

OMA_OVERRIDES_URL = f"https://raw.githubusercontent.com/{REGISTRY}/main/data/status_overrides.json"
OMA_OPEN_PULL_REQUESTS = """query($perPage: Int!, $cursor: String) {
  repository(owner: "lefttosolve2", name: "open-math-agents") {
    pullRequests(states: OPEN, first: $perPage, orderBy: {field: UPDATED_AT, direction: DESC}, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes { title headRefName labels(first: 10) { nodes { name } } }
    }
  }
}"""
_OMA_NON_PROOF_LABELS = ("proposal", "infra", "statement")
_OMA_NON_PROOF_TITLE_RE = re.compile(
    r"^\s*(?:problem\s+proposal|physics\s+proposal|statement|\[?infra\]?|catalog|check\.sh"
    r"|review(?:\s+verdicts)?|fix|chore|docs|ci|refactor)\s*[:\s]",
    re.I,
)
_OMA_NON_PROOF_BRANCH_RE = re.compile(
    r"(?:^|/)(?:stmt|statement|infra|proposal)[-_]",
    re.I,
)
_OMA_NON_PROOF_BRANCH_PREFIX_RE = re.compile(
    r"^(?:stmt|statement|infra|proposal|fix|chore|docs|ci|refactor)/",
    re.I,
)
_OMA_PROOF_PATH_RE = re.compile(r"(?:^|[\s`\"'(\[])proofs/([^\s/\"'`)>\]]+)\.lean\b")
_OMA_PROOF_TITLE_PREFIX_RE = re.compile(
    r"^(?:(?:proof|disproof|refutation)\s+(?:of|for)\s+"
    r"|(?:proof|disproof|prove|disprove|solve|solved|refute|refutation|claim|submit|wip)\s*[:/]\s*"
    r"|(?:prove|disprove|solve|refute)\s+)",
    re.I,
)
_OMA_TARGET_TOKEN_RE = re.compile(r"^([A-Za-z0-9_.«»-]+)(?:$|\s*[:(—]|\s+)")
_OMA_BRANCH_PROOF_PREFIX_RE = re.compile(r"^(?:proof|disproof|solve|claim)[-_]", re.I)


def aimed_pull_requests():
    """Count, for each problem file, the open pull requests that touch at most three problem files."""
    aimed, cursor = collections.Counter(), None
    while True:
        command = ["gh", "api", "graphql", "-f", f"query={PULL_REQUESTS}"]
        if cursor:
            command += ["-f", f"cursor={cursor}"]
        page = json.loads(subprocess.run(command, check=True, capture_output=True, text=True).stdout)
        page = page["data"]["repository"]["pullRequests"]
        for node in page["nodes"]:
            paths = [f["path"] for f in node["files"]["nodes"] if f["path"].startswith("FormalConjectures/")]
            if 1 <= len(paths) <= 3:
                aimed.update(paths)
        if not page["pageInfo"]["hasNextPage"]:
            return aimed
        cursor = page["pageInfo"]["endCursor"]


def aimed_issues(open_records):
    """Count, for each open declaration, the open upstream issues that reference its file or ID."""
    sys.path.insert(0, str(ROOT))
    from tools.index_formal_conjectures import ConjectureRecord, UpstreamActivityItem, attach_upstream_activity

    items, cursor = [], None
    while True:
        command = ["gh", "api", "graphql", "-f", f"query={OPEN_ISSUES}"]
        if cursor:
            command += ["-f", f"cursor={cursor}"]
        page = json.loads(subprocess.run(command, check=True, capture_output=True, text=True).stdout)
        page = page["data"]["repository"]["issues"]
        for node in page["nodes"]:
            if not node:
                continue
            items.append(
                UpstreamActivityItem(
                    number=int(node["number"]),
                    kind="issue",
                    state=str(node.get("state") or "open").lower(),
                    title=str(node.get("title") or ""),
                    url=str(node.get("url") or ""),
                    body_excerpt=str(node.get("body") or "")[:2000],
                )
            )
        if not page["pageInfo"]["hasNextPage"]:
            break
        cursor = page["pageInfo"]["endCursor"]

    records = [
        ConjectureRecord(
            declaration=r["declaration"],
            kind=str(r.get("kind") or "theorem"),
            path=r["path"],
            line=int(r.get("line") or 0),
            source=r["source"],
            category=r["category"],
            is_question=bool(r.get("is_question")),
            ams=tuple(r.get("ams") or ()),
            has_sorry=bool(r.get("has_sorry")),
            formal_proof=r.get("formal_proof"),
        )
        for r in open_records
    ]
    attached = attach_upstream_activity(records, items)
    return {rec.declaration: len(rec.upstream_issues or ()) for rec in attached}


def sync_oma_cache(cache_dir):
    """Clone or update a shallow sparse checkout of lefttosolve2/open-math-agents data files."""
    cache_dir = Path(cache_dir)
    if not (cache_dir / ".git").exists():
        cache_dir.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["git", "clone", "-q", "--depth", "1", "--filter=blob:none", "--sparse", OMA_UPSTREAM, str(cache_dir)],
            check=True,
        )
    git(cache_dir, "sparse-checkout", "set", "--no-cone", *OMA_SPARSE_PATHS)
    git(cache_dir, "fetch", "-q", "--depth", "1", "origin", "HEAD")
    git(cache_dir, "checkout", "-q", "FETCH_HEAD")
    return cache_dir


def load_oma_status_overrides(oma_cache=None):
    """Load status_overrides.json entries from a local OMA cache, falling back to raw HTTP and gh."""
    if oma_cache is not None:
        cached = Path(oma_cache) / "data" / "status_overrides.json"
        if cached.is_file():
            return json.loads(cached.read_text(encoding="utf-8")).get("entries", [])
    request = urllib.request.Request(
        OMA_OVERRIDES_URL,
        headers={"Accept": "application/json", "User-Agent": "frontier-map-builder"},
    )
    try:
        with urllib.request.urlopen(request, timeout=20) as response:
            return json.load(response).get("entries", [])
    except Exception:
        try:
            raw = subprocess.run(
                [
                    "gh", "api",
                    f"repos/{REGISTRY}/contents/data/status_overrides.json",
                    "-H", "Accept: application/vnd.github.raw+json",
                ],
                check=True,
                capture_output=True,
                text=True,
                timeout=20,
            ).stdout
            return json.loads(raw).get("entries", [])
        except Exception:
            return []


def load_oma_elsewhere_cleared(oma_cache=None):
    """Load overturned false-positive solved-elsewhere IDs from data/elsewhere_cleared.json."""
    if oma_cache is None:
        return set()
    cleared_path = Path(oma_cache) / "data" / "elsewhere_cleared.json"
    if not cleared_path.is_file():
        return set()
    try:
        payload = json.loads(cleared_path.read_text(encoding="utf-8"))
    except Exception:
        return set()
    entries = payload.get("entries") if isinstance(payload, dict) and "entries" in payload else payload
    cleared = set()
    if isinstance(entries, dict):
        for key in entries:
            norm = _normalize_decl(key)
            if norm:
                cleared.add(norm)
    elif isinstance(entries, list):
        for item in entries:
            raw = item.get("id") if isinstance(item, dict) else item
            norm = _normalize_decl(raw)
            if norm:
                cleared.add(norm)
    return cleared


def load_oma_settled_elsewhere(oma_cache=None):
    """Load settled-elsewhere IDs from OMA, subtracting overturned entries in elsewhere_cleared.json."""
    if oma_cache is None:
        return set()
    data_dir = Path(oma_cache) / "data"
    candidates = []
    top_file = data_dir / "settled_elsewhere.json"
    if top_file.is_file():
        candidates.append(top_file)
    sub_dir = data_dir / "settled_elsewhere"
    if sub_dir.is_dir():
        candidates.extend(sorted(p for p in sub_dir.glob("*.json") if p.is_file()))

    settled = set()
    for path in candidates:
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            continue
        entries = payload.get("entries") if isinstance(payload, dict) and "entries" in payload else payload
        if isinstance(entries, dict):
            for key in entries:
                norm = _normalize_decl(key)
                if norm:
                    settled.add(norm)
        elif isinstance(entries, list):
            for item in entries:
                raw = item.get("id") if isinstance(item, dict) else item
                norm = _normalize_decl(raw)
                if norm:
                    settled.add(norm)

    cleared_lower = {name.lower() for name in load_oma_elsewhere_cleared(oma_cache=oma_cache)}
    if cleared_lower:
        settled = {name for name in settled if name.lower() not in cleared_lower}
    return settled


def load_oma_placeholders(oma_cache=None):
    """Load Formal Conjectures declarations using placeholder answers from OMA data/placeholders.json."""
    if oma_cache is None:
        return set()
    path = Path(oma_cache) / "data" / "placeholders.json"
    if not path.is_file():
        return set()
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return set()
    if isinstance(payload, dict):
        return {_normalize_decl(k) for k in payload if _normalize_decl(k)}
    if isinstance(payload, list):
        return {_normalize_decl(x) for x in payload if _normalize_decl(x)}
    return set()


def load_oma_statements(oma_cache=None):
    """Load problem IDs that OMA already formalized in Lean 4 from data/statements.json."""
    if oma_cache is None:
        return set()
    path = Path(oma_cache) / "data" / "statements.json"
    if not path.is_file():
        return set()
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return set()
    if isinstance(payload, dict):
        return {_normalize_decl(k).lower() for k in payload if _normalize_decl(k)}
    if isinstance(payload, list):
        return {_normalize_decl(x).lower() for x in payload if _normalize_decl(x)}
    return set()


def load_oma_extra2(oma_cache=None):
    """Load OMA data/extra2.json when present in the local sparse checkout."""
    if oma_cache is None:
        return None
    path = Path(oma_cache) / "data" / "extra2.json"
    if not path.is_file():
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return None


def _normalize_decl(name):
    """Strip Lean guillemets («...») so declarations match OMA proofs/ filenames and Palomar theorem_names."""
    return str(name or "").replace("«", "").replace("»", "").strip()


def _prefer_status(current, candidate):
    """Choose the higher-precedence status ('solved' > 'claimed' > other non-empty)."""
    if not candidate:
        return current
    if not current:
        return candidate
    if STATUS_PRIORITY.get(candidate, 1) > STATUS_PRIORITY.get(current, 1):
        return candidate
    return current


def load_oma_proof_names(oma_cache=None):
    """List accepted proof declaration stems from lefttosolve2/open-math-agents proofs/*.lean without fetching blobs."""
    paths = []
    if oma_cache is not None and (Path(oma_cache) / ".git").exists():
        try:
            paths = git(oma_cache, "ls-tree", "-r", "--name-only", "HEAD", "proofs").splitlines()
        except Exception:
            paths = []
    elif oma_cache is not None and (Path(oma_cache) / "proofs").is_dir():
        paths = [
            f"proofs/{p.name}"
            for p in (Path(oma_cache) / "proofs").iterdir()
            if p.is_file()
        ]
    elif oma_cache is not None:
        paths = []
    else:
        try:
            root_tree = json.loads(
                subprocess.run(
                    ["gh", "api", f"repos/{REGISTRY}/git/trees/main"],
                    check=True,
                    capture_output=True,
                    text=True,
                    timeout=20,
                ).stdout
            )
            proofs_sha = next(
                (
                    item["sha"]
                    for item in root_tree.get("tree", [])
                    if item.get("path") == "proofs" and item.get("type") == "tree"
                ),
                None,
            )
            if proofs_sha:
                sub_tree = json.loads(
                    subprocess.run(
                        ["gh", "api", f"repos/{REGISTRY}/git/trees/{proofs_sha}"],
                        check=True,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    ).stdout
                )
                paths = [
                    f"proofs/{item['path']}"
                    for item in sub_tree.get("tree", [])
                    if item.get("type") == "blob"
                ]
        except Exception:
            paths = []

    stems = set()
    for p in paths:
        if p.startswith("proofs/") and p.endswith(".lean") and p.count("/") == 1:
            stems.add(_normalize_decl(p[len("proofs/"):-len(".lean")]))
    return stems


def _looks_like_problem_id(token):
    """Return True when token has the shape of a declaration or external problem ID."""
    return len(token) >= 3 and any(ch in token for ch in ".-_")


def _extract_pr_labels(pr):
    labels = pr.get("labels")
    if isinstance(labels, dict):
        labels = labels.get("nodes") or []
    result = []
    for item in labels or ():
        if isinstance(item, dict) and item.get("name"):
            result.append(str(item["name"]).strip().lower())
        elif isinstance(item, str) and item.strip():
            result.append(item.strip().lower())
    return result


def _extract_oma_pr_names(pr_nodes):
    """Extract normalized problem/declaration IDs from open OMA pull request metadata."""
    names = set()
    for pr in pr_nodes or ():
        if not isinstance(pr, dict):
            continue
        title = str(pr.get("title") or "").strip()
        head = pr.get("headRefName")
        if head is None and isinstance(pr.get("head"), dict):
            head = pr["head"].get("ref")
        head = str(head or "").strip()
        labels = _extract_pr_labels(pr)

        if any(any(skip in label for skip in _OMA_NON_PROOF_LABELS) for label in labels):
            continue
        if title and _OMA_NON_PROOF_TITLE_RE.search(title):
            continue
        if head and (_OMA_NON_PROOF_BRANCH_PREFIX_RE.search(head) or _OMA_NON_PROOF_BRANCH_RE.search(head)):
            continue

        for match in _OMA_PROOF_PATH_RE.finditer(title):
            norm = _normalize_decl(match.group(1))
            if norm:
                names.add(norm)

        cleaned_title = _OMA_PROOF_TITLE_PREFIX_RE.sub("", title).strip()
        m_tok = _OMA_TARGET_TOKEN_RE.match(cleaned_title)
        if m_tok:
            raw_tok = m_tok.group(1).rstrip(".")
            if raw_tok.endswith(".lean"):
                raw_tok = raw_tok[:-len(".lean")]
            norm = _normalize_decl(raw_tok)
            if _looks_like_problem_id(norm):
                names.add(norm)

        if head:
            tail = head.rsplit("/", 1)[-1].strip()
            tail = _OMA_BRANCH_PROOF_PREFIX_RE.sub("", tail)
            norm_branch = _normalize_decl(tail)
            if _looks_like_problem_id(norm_branch):
                names.add(norm_branch)
    return names


def load_oma_open_pr_names(max_pages=OMA_OPEN_PR_MAX_PAGES, per_page=100, runner=subprocess.run):
    """Fetch recent open pull requests on lefttosolve2/open-math-agents and extract claimed IDs."""
    per_page = max(1, min(int(per_page), 100))
    names = set()
    cursor = None
    for _ in range(max(0, int(max_pages))):
        command = [
            "gh", "api", "graphql",
            "-f", f"query={OMA_OPEN_PULL_REQUESTS}",
            "-F", f"perPage={per_page}",
        ]
        if cursor:
            command += ["-f", f"cursor={cursor}"]
        try:
            proc = runner(command, check=True, capture_output=True, text=True, timeout=30)
            payload = json.loads(proc.stdout)
            pr_conn = payload["data"]["repository"]["pullRequests"]
        except Exception:
            break
        names.update(_extract_oma_pr_names(pr_conn.get("nodes") or ()))
        page_info = pr_conn.get("pageInfo") or {}
        if not page_info.get("hasNextPage") or not page_info.get("endCursor"):
            break
        cursor = page_info["endCursor"]
    return names


def _compact_palomar_entry(entry):
    return {
        "id": str(entry.get("id") or ""),
        "status": str(entry.get("status") or ""),
        "title": str(entry.get("title") or ""),
        "theorem_names": list((entry.get("formalization") or {}).get("theorem_names") or []),
        "repository": str((entry.get("source") or {}).get("repository") or ""),
    }


def load_palomar_results(palomar_cache=None):
    """Fetch Palomar Registry entries via cursor pagination, caching by (revision, release) when palomar_cache is given."""
    cached_payload = None
    if palomar_cache is not None and Path(palomar_cache).is_file():
        try:
            cached_payload = json.loads(Path(palomar_cache).read_text(encoding="utf-8"))
        except Exception:
            cached_payload = None

    headers = {"Accept": "application/json", "User-Agent": "frontier-map-builder"}
    conn = None
    try:
        conn = http.client.HTTPSConnection(PALOMAR_HOST, timeout=20)
        conn.request("GET", PALOMAR_RESULTS_PATH, headers=headers)
        resp = conn.getresponse()
        if resp.status != 200:
            raise RuntimeError(f"Palomar API returned HTTP {resp.status}")
        page = json.loads(resp.read().decode("utf-8"))
        revision = page.get("revision")
        release = page.get("release")

        if (
            isinstance(cached_payload, dict)
            and cached_payload.get("revision") == revision
            and cached_payload.get("release") == release
            and isinstance(cached_payload.get("entries"), list)
        ):
            return cached_payload["entries"]

        entries = [_compact_palomar_entry(e) for e in (page.get("entries") or []) if isinstance(e, dict)]
        cursor = page.get("next")
        while cursor:
            path = f"{PALOMAR_RESULTS_PATH}?cursor={urllib.parse.quote(str(cursor), safe='')}"
            conn.request("GET", path, headers=headers)
            resp = conn.getresponse()
            if resp.status != 200:
                raise RuntimeError(f"Palomar API pagination returned HTTP {resp.status}")
            page = json.loads(resp.read().decode("utf-8"))
            entries.extend(_compact_palomar_entry(e) for e in (page.get("entries") or []) if isinstance(e, dict))
            cursor = page.get("next")

        if palomar_cache is not None:
            cache_path = Path(palomar_cache)
            cache_path.parent.mkdir(parents=True, exist_ok=True)
            tmp = cache_path.parent / f".{cache_path.name}.tmp.{os.getpid()}"
            try:
                tmp.write_text(
                    json.dumps({"revision": revision, "release": release, "entries": entries}),
                    encoding="utf-8",
                )
                os.replace(tmp, cache_path)
            finally:
                if tmp.exists():
                    tmp.unlink()
        return entries
    except Exception:
        if isinstance(cached_payload, dict) and isinstance(cached_payload.get("entries"), list):
            return cached_payload["entries"]
        return []
    finally:
        if conn is not None:
            conn.close()


def _palomar_theorem_set(palomar_entries):
    """Extract normalized exact theorem names from registered Palomar Registry entries."""
    theorems = set()
    for entry in palomar_entries or ():
        if not isinstance(entry, dict):
            continue
        status = str(entry.get("status") or "").strip().lower()
        if status and status != "registered":
            continue
        names = entry.get("theorem_names")
        if names is None:
            names = (entry.get("formalization") or {}).get("theorem_names")
        for tn in names or ():
            norm = _normalize_decl(tn)
            if norm:
                theorems.add(norm)
    return theorems


def _palomar_arxiv_ids(palomar_entries):
    """Extract arXiv IDs explicitly referenced by registered Palomar Registry entries."""
    arxiv_ids = set()
    for entry in palomar_entries or ():
        if not isinstance(entry, dict):
            continue
        status = str(entry.get("status") or "").strip().lower()
        if status and status != "registered":
            continue
        names = entry.get("theorem_names")
        if names is None:
            names = (entry.get("formalization") or {}).get("theorem_names")
        repo = entry.get("repository")
        if repo is None:
            repo = (entry.get("source") or {}).get("repository")
        parts = [str(entry.get("title") or ""), str(repo or "")]
        parts.extend(str(tn or "") for tn in (names or ()))
        for match in PALOMAR_ARXIV_ID_RE.finditer("\n".join(parts)):
            arxiv_ids.add(match.group(1).lower())
    return arxiv_ids


_YAML_ITEM_NUMBER_RE = re.compile(r"^-\s+number\s*:\s*(.+?)\s*$")
_YAML_KV_RE = re.compile(r"^([A-Za-z0-9_]+)\s*:(?:\s+(.*?))?\s*$")


def _unquote_yaml_scalar(raw):
    text = str(raw or "").strip()
    if not text:
        return ""
    if text[0] in ("'", '"'):
        quote = text[0]
        end = text.find(quote, 1)
        if end != -1:
            return text[1:end].strip()
        return text[1:].strip()
    return text.split("#", 1)[0].strip()


def parse_erdos_problems_yaml(yaml_text):
    """Parse teorth/erdosproblems data/problems.yaml with stdlib into {number: {number, status, formalized, proof_claims}}."""
    entries = {}
    current = None
    field_indent = None
    section = None
    section_indent = -1
    sub_indent = None

    for raw_line in str(yaml_text or "").splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue

        m_num = _YAML_ITEM_NUMBER_RE.match(raw_line)
        if m_num:
            num = _unquote_yaml_scalar(m_num.group(1))
            if num:
                current = {"number": num, "status": "", "formalized": "", "proof_claims": 0}
                entries[num] = current
            else:
                current = None
            field_indent = None
            section = None
            section_indent = -1
            sub_indent = None
            continue

        if current is None:
            continue

        indent = len(raw_line) - len(raw_line.lstrip(" "))
        if field_indent is None and indent > 0:
            field_indent = indent

        if field_indent is not None and indent <= field_indent:
            m_kv = _YAML_KV_RE.match(stripped)
            if m_kv:
                key = m_kv.group(1)
                raw_val = (m_kv.group(2) or "").strip()
                if not raw_val or raw_val.startswith("#"):
                    section = key
                    section_indent = indent
                    sub_indent = None
                else:
                    val = _unquote_yaml_scalar(raw_val)
                    section = None
                    section_indent = -1
                    sub_indent = None
                    if key == "status":
                        current["status"] = val
                    elif key == "formalized":
                        current["formalized"] = val
            else:
                section = None
                section_indent = -1
                sub_indent = None
            continue

        if section is not None and indent > section_indent:
            if sub_indent is None:
                sub_indent = indent
            if indent != sub_indent:
                continue
            m_kv = _YAML_KV_RE.match(stripped)
            if not m_kv:
                continue
            key = m_kv.group(1)
            val = _unquote_yaml_scalar(m_kv.group(2) or "")
            if section == "status" and key == "state":
                current["status"] = val
            elif section == "formalized" and key == "state":
                current["formalized"] = val
            elif section == "forum" and key == "proof_claims":
                try:
                    current["proof_claims"] = max(0, int(val))
                except ValueError:
                    pass

    return entries


def erdos_problem_status(entry):
    """Map an erdosproblems problems.yaml entry to 'solved', 'claimed', or ''."""
    if not isinstance(entry, dict):
        return ""
    state = str(entry.get("status") or "").strip().lower()
    if any(state.startswith(prefix) for prefix in ERDOS_SETTLED_PREFIXES):
        return "solved"
    try:
        proof_claims = int(entry.get("proof_claims") or 0)
    except (TypeError, ValueError):
        proof_claims = 0
    if proof_claims > 0:
        return "claimed"
    return ""


def _fetch_erdos_problems_yaml(url=ERDOS_PROBLEMS_URL, timeout=20):
    if url == ERDOS_PROBLEMS_URL:
        res = fetch_erdos_problems_yaml(timeout=timeout)
        if res.status in ("ok", "fallback_ok") and res.items:
            return str(res.items[0].get("yaml") or "")
        raise RuntimeError(res.error or f"erdosproblems fetch failed ({res.status})")
    request = urllib.request.Request(url, headers={"User-Agent": "frontier-map-builder"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read().decode("utf-8")


def load_erdos_problem_statuses(erdos_cache=None, fetcher=None, venue_health_out=None):
    """Fetch teorth/erdosproblems data/problems.yaml, cache locally, and return {number: 'solved'|'claimed'}."""
    cached_text = None
    if erdos_cache is not None and Path(erdos_cache).is_file():
        try:
            cached_text = Path(erdos_cache).read_text(encoding="utf-8")
        except Exception:
            cached_text = None

    parsed = {}
    try:
        if fetcher is not None:
            yaml_text = fetcher(ERDOS_PROBLEMS_URL)
            fetch_status, fetch_backend, fetch_err = "ok", "custom", ""
        else:
            res = fetch_erdos_problems_yaml()
            if res.status not in ("ok", "fallback_ok") or not res.items:
                raise RuntimeError(res.error or f"erdosproblems fetch failed ({res.status})")
            yaml_text = str(res.items[0].get("yaml") or "")
            fetch_status, fetch_backend, fetch_err = res.status, res.backend, res.error
        parsed = parse_erdos_problems_yaml(yaml_text)
        if not parsed:
            raise RuntimeError("Parsed zero entries from erdosproblems problems.yaml")
        if venue_health_out is not None:
            venue_health_out["erdosproblems"] = {
                "status": fetch_status,
                "backend": fetch_backend,
                "error": fetch_err,
            }
        if erdos_cache is not None:
            cache_path = Path(erdos_cache)
            cache_path.parent.mkdir(parents=True, exist_ok=True)
            tmp = cache_path.parent / f".{cache_path.name}.tmp.{os.getpid()}"
            try:
                tmp.write_text(yaml_text, encoding="utf-8")
                os.replace(tmp, cache_path)
            finally:
                if tmp.exists():
                    tmp.unlink()
    except Exception as exc:
        if cached_text:
            parsed = parse_erdos_problems_yaml(cached_text)
            if venue_health_out is not None:
                venue_health_out["erdosproblems"] = {
                    "status": "stale_cache",
                    "backend": "local_cache",
                    "error": str(exc),
                }
        else:
            if venue_health_out is not None:
                venue_health_out["erdosproblems"] = {
                    "status": "error",
                    "backend": "raw_github",
                    "error": str(exc),
                }
            return {}

    statuses = {}
    for number, entry in parsed.items():
        mapped = erdos_problem_status(entry)
        if mapped:
            statuses[str(number)] = mapped
    return statuses


def oma_status_overrides(
    open_records,
    entries=None,
    oma_cache=None,
    proof_names=None,
    palomar_entries=None,
    palomar_cache=None,
    open_pr_names=None,
    settled_names=None,
    erdos_statuses=None,
    erdos_cache=None,
    placeholder_names=None,
    cleared_names=None,
):
    """Match open declarations against OMA overrides/proofs/settled_elsewhere/placeholders/open PRs, Palomar, and erdosproblems."""
    live_mode = entries is None
    if entries is None:
        entries = load_oma_status_overrides(oma_cache=oma_cache)
    if proof_names is None:
        if live_mode or oma_cache is not None:
            proof_names = load_oma_proof_names(oma_cache=oma_cache)
        else:
            proof_names = ()
    if settled_names is None:
        if live_mode or oma_cache is not None:
            settled_names = load_oma_settled_elsewhere(oma_cache=oma_cache)
        else:
            settled_names = ()
    if placeholder_names is None:
        if live_mode or oma_cache is not None:
            placeholder_names = load_oma_placeholders(oma_cache=oma_cache)
        else:
            placeholder_names = ()
    if palomar_entries is None:
        if live_mode:
            palomar_entries = load_palomar_results(palomar_cache=palomar_cache)
        else:
            palomar_entries = ()
    if open_pr_names is None:
        if live_mode:
            open_pr_names = load_oma_open_pr_names()
        else:
            open_pr_names = ()
    if erdos_statuses is None:
        if live_mode:
            erdos_statuses = load_erdos_problem_statuses(erdos_cache=erdos_cache)
        else:
            erdos_statuses = {}

    cleared_lower = {_normalize_decl(p).lower() for p in (cleared_names or ()) if _normalize_decl(p)}
    normalized_proofs = {_normalize_decl(p) for p in proof_names if _normalize_decl(p)}
    normalized_settled = {
        _normalize_decl(p)
        for p in settled_names
        if _normalize_decl(p) and _normalize_decl(p).lower() not in cleared_lower
    }
    normalized_settled_lower = {p.lower() for p in normalized_settled}
    normalized_placeholders = {_normalize_decl(p) for p in placeholder_names if _normalize_decl(p)}
    normalized_placeholders_lower = {p.lower() for p in normalized_placeholders}
    normalized_open_prs = {_normalize_decl(p) for p in open_pr_names if _normalize_decl(p)}
    normalized_open_prs_lower = {p.lower() for p in normalized_open_prs}
    palomar_theorems = _palomar_theorem_set(palomar_entries)
    normalized_erdos = {
        str(k).strip(): str(v).strip()
        for k, v in (erdos_statuses or {}).items()
        if str(k).strip() and str(v).strip()
    }

    haystacks = [
        (
            str(entry.get("status") or ""),
            "\n".join(
                [
                    str(entry.get("id") or ""),
                    str(entry.get("title") or ""),
                    str(entry.get("summary") or ""),
                    " ".join(str(s) for s in (entry.get("sources") or [])),
                ]
            ).lower(),
        )
        for entry in (entries or ())
        if isinstance(entry, dict) and entry.get("status")
    ]

    matched = {}
    for r in open_records:
        decl = r["declaration"]
        norm_decl = _normalize_decl(decl)
        status_out = ""

        if (
            norm_decl in normalized_proofs
            or norm_decl in palomar_theorems
            or norm_decl in normalized_settled
            or norm_decl.lower() in normalized_settled_lower
        ):
            status_out = _prefer_status(status_out, "solved")

        if norm_decl in normalized_open_prs or norm_decl.lower() in normalized_open_prs_lower:
            status_out = _prefer_status(status_out, "claimed")

        if norm_decl in normalized_placeholders or norm_decl.lower() in normalized_placeholders_lower:
            status_out = _prefer_status(status_out, "placeholder")

        stem = Path(r["path"]).stem
        source = r["source"]
        if (
            normalized_erdos
            and source == "ErdosProblems"
            and stem.isdigit()
            and norm_decl.lower() == f"erdos{stem}.erdos_{stem}"
        ):
            status_out = _prefer_status(status_out, normalized_erdos.get(stem, ""))

        if status_out != "solved" and haystacks:
            patterns = [re.compile(rf"(?<![a-z0-9_]){re.escape(decl.lower())}(?![a-z0-9_])")]
            if source == "OEIS" and stem.isdigit():
                num_int = int(stem)
                patterns.append(re.compile(rf"(?<![a-z0-9])a0*{num_int}(?!\d)"))
            elif source == "ErdosProblems" and stem.isdigit():
                num_int = int(stem)
                patterns.append(re.compile(rf"(?<![a-z0-9])erd[oőö]s[\s_-]*(?:problem[\s_#-]*)?{num_int}(?!\d)"))
            elif source == "Arxiv":
                m_arxiv = re.search(r"(\d{4}\.\d{4,5})", r["path"])
                if m_arxiv:
                    patterns.append(re.compile(rf"(?<!\d){re.escape(m_arxiv.group(1))}(?!\d)"))
            for status, text in haystacks:
                if any(p.search(text) for p in patterns):
                    status_out = _prefer_status(status_out, status)

        if status_out:
            matched[decl] = status_out
    return matched


def _clean_text(value):
    return re.sub(r"\s+", " ", str(value or "")).strip()


def _primary_area(item):
    fields = item.get("fields")
    if isinstance(fields, list) and fields:
        first = _clean_text(fields[0])
        if first:
            return first
    return _clean_text(item.get("area") or "")


def _primary_tag(tags):
    if not isinstance(tags, list):
        return ""
    generic = {"open-problems", "open-problem", "conjectures", "conjecture", "reference-request"}
    cleaned = [_clean_text(tag) for tag in tags if _clean_text(tag)]
    for tag in cleaned:
        if tag.lower() not in generic:
            return tag
    return cleaned[0] if cleaned else ""


def _normalize_arxiv_id(raw_id):
    """Strip arXiv URL/prefix and version suffix (vN), returning the canonical ID."""
    text = _clean_text(raw_id)
    text = re.sub(r"^https?://arxiv\.org/abs/", "", text, flags=re.I)
    text = re.sub(r"^arxiv:", "", text, flags=re.I).strip()
    text = re.sub(r"v\d+$", "", text, flags=re.I).strip()
    return text


def _arxiv_poses_open_problem(title, summary):
    """Return True when an arXiv abstract poses an open problem or conjecture without being a solution/survey."""
    return arxiv_poses_open_problem(title, summary)


def parse_arxiv_open_problems(xml_text, default_category="", cutoff=None):
    """Parse arXiv Atom XML into normalized open-problem entries filtered by date and abstract."""
    root = ET.fromstring(xml_text)
    rows = []
    for entry in root.findall("atom:entry", ARXIV_ATOM_NS):
        published_raw = (
            entry.findtext("atom:published", "", ARXIV_ATOM_NS)
            or entry.findtext("atom:updated", "", ARXIV_ATOM_NS)
            or ""
        ).strip()
        if cutoff is not None and published_raw:
            try:
                published_dt = datetime.datetime.fromisoformat(published_raw.replace("Z", "+00:00"))
                if published_dt.tzinfo is None:
                    published_dt = published_dt.replace(tzinfo=datetime.timezone.utc)
                if published_dt < cutoff:
                    continue
            except ValueError:
                pass

        clean_id = _normalize_arxiv_id(entry.findtext("atom:id", "", ARXIV_ATOM_NS))
        title = _clean_text(entry.findtext("atom:title", "", ARXIV_ATOM_NS))
        summary = _clean_text(entry.findtext("atom:summary", "", ARXIV_ATOM_NS))
        if not clean_id or not title or not _arxiv_poses_open_problem(title, summary):
            continue

        primary_el = entry.find("arxiv:primary_category", ARXIV_ATOM_NS)
        primary_cat = _clean_text(primary_el.attrib.get("term")) if primary_el is not None else ""
        if not primary_cat:
            cat_el = entry.find("atom:category", ARXIV_ATOM_NS)
            primary_cat = _clean_text(cat_el.attrib.get("term")) if cat_el is not None else ""
        if not primary_cat:
            primary_cat = _clean_text(default_category)

        rows.append(
            {
                "id": f"arxiv-{clean_id.lower()}",
                "collection": ARXIV_COLLECTION,
                "title": title,
                "area": primary_cat,
                "url": f"https://arxiv.org/abs/{clean_id}",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            }
        )
    return rows


def _fetch_arxiv_feed(url, timeout=30):
    request = urllib.request.Request(url, headers={"User-Agent": "frontier-map-builder"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read().decode("utf-8")


def _normalize_fallback_arxiv_rows(fallback_rows):
    normalized = []
    seen = set()
    for row in fallback_rows or ():
        if not isinstance(row, dict):
            continue
        pid = _clean_text(row.get("id"))
        if not pid or pid.lower() in seen:
            continue
        seen.add(pid.lower())
        normalized.append(
            {
                "id": pid,
                "collection": ARXIV_COLLECTION,
                "title": _clean_text(row.get("title")) or pid,
                "area": _clean_text(row.get("area")),
                "url": _clean_text(row.get("url")),
                "source_registry": ARXIV_SOURCE_REGISTRY,
            }
        )
    return normalized


def load_arxiv_open_problems(
    categories=ARXIV_CATEGORIES,
    days=ARXIV_WINDOW_DAYS,
    max_results_per_category=ARXIV_MAX_RESULTS_PER_CATEGORY,
    max_entries=ARXIV_MAX_ENTRIES,
    now=None,
    fetcher=None,
    fallback_rows=(),
    sleep=None,
    venue_health_out=None,
):
    """Fetch recent arXiv math open-problem preprints via OAI-PMH + DataCite fallback (or custom Atom fetcher)."""
    if not categories:
        return []
    now_dt = now or datetime.datetime.now(datetime.timezone.utc)
    if now_dt.tzinfo is None:
        now_dt = now_dt.replace(tzinfo=datetime.timezone.utc)

    # Production default path: arXiv OAI-PMH across all math.* categories with DataCite fallback.
    if fetcher is None:
        res = fetch_arxiv_recent_open_problems(
            categories=categories,
            days=days,
            max_entries=max_entries,
            now=now_dt,
            classifier=_arxiv_poses_open_problem,
            sleep=sleep,
        )
        if res.status in ("ok", "fallback_ok"):
            if venue_health_out is not None:
                venue_health_out["arxiv_recent"] = {
                    "status": res.status,
                    "backend": res.backend,
                    "error": res.error,
                }
            return res.items
        restored = _normalize_fallback_arxiv_rows(fallback_rows)
        if venue_health_out is not None:
            venue_health_out["arxiv_recent"] = {
                "status": "stale_cache" if restored else res.status,
                "backend": "stale_csv" if restored else res.backend,
                "error": res.error,
            }
        return restored

    cutoff = now_dt - datetime.timedelta(days=days) if days and days > 0 else None
    wait = sleep if sleep is not None else (lambda _s: None)

    per_category = []
    succeeded = 0
    for idx, cat in enumerate(categories):
        if idx:
            wait(ARXIV_REQUEST_PAUSE)
        query = urllib.parse.urlencode(
            {
                "search_query": f"cat:{cat}",
                "sortBy": "submittedDate",
                "sortOrder": "descending",
                "max_results": int(max_results_per_category),
            }
        )
        url = f"{ARXIV_API_URL}?{query}"
        parsed = None
        for attempt in range(2):
            try:
                xml_text = fetcher(url)
                parsed = parse_arxiv_open_problems(xml_text, default_category=cat, cutoff=cutoff)
                break
            except Exception:
                if attempt == 0:
                    wait(ARXIV_RETRY_WAIT)
        if parsed is not None:
            per_category.append(parsed)
            succeeded += 1

    if succeeded == 0:
        restored = _normalize_fallback_arxiv_rows(fallback_rows)
        if venue_health_out is not None:
            venue_health_out["arxiv_recent"] = {
                "status": "stale_cache" if restored else "error",
                "backend": "stale_csv" if restored else "arxiv_atom",
                "error": "all categories failed",
            }
        return restored

    if venue_health_out is not None:
        venue_health_out["arxiv_recent"] = {"status": "ok", "backend": "arxiv_atom", "error": ""}

    deduped = []
    seen_ids = set()
    iters = [iter(bucket) for bucket in per_category]
    while iters:
        next_iters = []
        for it in iters:
            for item in it:
                key = item["id"].lower()
                if key in seen_ids:
                    continue
                seen_ids.add(key)
                deduped.append(item)
                if max_entries and len(deduped) >= max_entries:
                    return deduped
                next_iters.append(it)
                break
        iters = next_iters
    return deduped


def _iter_extra2_items(extra2_data):
    """Yield normalized dicts from OMA data/extra2.json (supporting both compact list rows and dict rows)."""
    if not isinstance(extra2_data, dict):
        return
    sources = extra2_data.get("sources") if isinstance(extra2_data.get("sources"), list) else []
    rows = extra2_data.get("rows")
    if not isinstance(rows, list):
        rows = extra2_data.get("problems") if isinstance(extra2_data.get("problems"), list) else []
    for row in rows:
        if isinstance(row, dict):
            pid = _clean_text(row.get("id"))
            if not pid:
                continue
            tags = row.get("tags") if isinstance(row.get("tags"), list) else []
            area = ""
            for tag in tags:
                norm_cat = normalize_arxiv_math_category(tag)
                if norm_cat:
                    area = norm_cat
                    break
            if not area:
                area = _primary_area(row) or _primary_tag(tags)
            yield {
                "id": pid,
                "title": _clean_text(row.get("title")) or pid,
                "source": _clean_text(row.get("source")) or "Other",
                "area": area,
                "url": _clean_text(row.get("url") or row.get("ref")),
                "tags": tags,
            }
        elif isinstance(row, list) and len(row) >= 6:
            pid = _clean_text(row[0])
            if not pid:
                continue
            title = _clean_text(row[1]) or pid
            src_raw = row[2]
            if isinstance(src_raw, int) and 0 <= src_raw < len(sources):
                source = _clean_text(sources[src_raw])
            else:
                source = _clean_text(src_raw) or "Other"
            fields = row[3] if isinstance(row[3], list) else []
            url = _clean_text(row[5])
            tags = row[9] if len(row) > 9 and isinstance(row[9], list) else []
            area = ""
            for tag in tags:
                norm_cat = normalize_arxiv_math_category(tag)
                if norm_cat:
                    area = norm_cat
                    break
            if not area:
                area = _clean_text(fields[0]) if fields else _primary_tag(tags)
            yield {
                "id": pid,
                "title": title,
                "source": source,
                "area": area,
                "url": url,
                "tags": tags,
            }


def summarize_extra2_oeis(extra2_data, *, override_entries=(), proof_names=(), settled_names=(), open_pr_names=()):
    """Return (oeis_total, oeis_flagged, extra2_arxiv_total) from OMA extra2.json without materializing OEIS rows."""
    if not isinstance(extra2_data, dict):
        return 0, 0, 0
    override_by_id = {
        str(e["id"]).strip().lower(): str(e["status"]).strip()
        for e in (override_entries or ())
        if isinstance(e, dict) and e.get("id") and e.get("status")
    }
    proofs_l = {_normalize_decl(n).lower() for n in (proof_names or ()) if _normalize_decl(n)}
    settled_l = {_normalize_decl(n).lower() for n in (settled_names or ()) if _normalize_decl(n)}
    open_prs_l = {_normalize_decl(n).lower() for n in (open_pr_names or ()) if _normalize_decl(n)}

    oeis_rows = 0
    oeis_flagged = 0
    arxiv_rows = 0
    for item in _iter_extra2_items(extra2_data):
        if item["source"] == OMA_OEIS_COLLECTION:
            oeis_rows += 1
            key = _normalize_decl(item["id"]).lower()
            if (
                override_by_id.get(key) in ("claimed", "solved")
                or key in proofs_l
                or key in settled_l
                or key in open_prs_l
            ):
                oeis_flagged += 1
        elif item["source"] == OMA_EXTRA2_ARXIV_COLLECTION:
            arxiv_rows += 1

    meta_counts = (extra2_data.get("meta") or {}).get("counts") if isinstance(extra2_data.get("meta"), dict) else {}
    if isinstance(meta_counts, dict):
        if oeis_rows == 0 and isinstance(meta_counts.get(OMA_OEIS_COLLECTION), int):
            oeis_rows = int(meta_counts[OMA_OEIS_COLLECTION])
        if arxiv_rows == 0 and isinstance(meta_counts.get(OMA_EXTRA2_ARXIV_COLLECTION), int):
            arxiv_rows = int(meta_counts[OMA_EXTRA2_ARXIV_COLLECTION])
    return oeis_rows, oeis_flagged, arxiv_rows


def _round_robin_items(items, key_fn, limit):
    if not limit or limit <= 0 or len(items) <= limit:
        return list(items)
    buckets = collections.defaultdict(list)
    for item in items:
        buckets[key_fn(item)].append(item)
    iters = [iter(buckets[k]) for k in sorted(buckets)]
    out = []
    while iters and len(out) < limit:
        next_iters = []
        for it in iters:
            nxt = next(it, None)
            if nxt is not None:
                out.append(nxt)
                if len(out) >= limit:
                    return out
                next_iters.append(it)
        iters = next_iters
    return out


def _external_id_aliases(pid):
    """Return normalized lowercase lookup keys for an external problem ID, including arXiv dot/hyphen variants."""
    norm_lower = _normalize_decl(pid).lower()
    if not norm_lower:
        return ()
    aliases = [norm_lower]
    if norm_lower.startswith("arxiv-"):
        arxiv_num = norm_lower[len("arxiv-"):].strip()
        if arxiv_num:
            for alt in (f"arxiv-{arxiv_num.replace('.', '-')}", f"arxiv-{arxiv_num.replace('-', '.')}"):
                if alt not in aliases:
                    aliases.append(alt)
    return tuple(aliases)


def extract_external_targets(
    extra_data,
    curated_data,
    stackexchange_data,
    override_entries=(),
    proof_names=(),
    open_pr_names=(),
    palomar_entries=(),
    arxiv_entries=(),
    stackexchange_limit=DEFAULT_STACKEXCHANGE_LIMIT,
    settled_names=(),
    erdos_statuses=None,
    local_status_index=None,
    extra2_data=None,
    aimpl_entries=(),
    live_mo_entries=(),
    hexagon_works=(),
    mathse_limit=DEFAULT_MATHSE_LIMIT,
    extra2_arxiv_limit=EXTRA2_ARXIV_LIMIT,
    hexagon_open_limit=HEXAGON_OPEN_LIMIT,
    cleared_names=(),
):
    """Normalize non-Formal-Conjectures open problems from OMA, AIMPL, MathOverflow, HexagonMath, and arXiv."""
    override_by_id = {
        str(entry["id"]).strip().lower(): str(entry["status"]).strip()
        for entry in override_entries
        if isinstance(entry, dict) and entry.get("id") and entry.get("status")
    }
    override_haystacks = [
        (
            str(entry.get("status") or "").strip(),
            "\n".join(
                [
                    str(entry.get("id") or ""),
                    str(entry.get("title") or ""),
                    str(entry.get("summary") or ""),
                    " ".join(str(s) for s in (entry.get("sources") or [])),
                ]
            ).lower(),
        )
        for entry in (override_entries or ())
        if isinstance(entry, dict) and entry.get("status")
    ]
    cleared_lower = {_normalize_decl(name).lower() for name in (cleared_names or ()) if _normalize_decl(name)}
    normalized_proofs_lower = {_normalize_decl(name).lower() for name in proof_names if _normalize_decl(name)}
    normalized_settled_lower = {
        _normalize_decl(name).lower()
        for name in settled_names
        if _normalize_decl(name) and _normalize_decl(name).lower() not in cleared_lower
    }
    normalized_open_prs_lower = {_normalize_decl(name).lower() for name in open_pr_names if _normalize_decl(name)}
    palomar_theorems_lower = {name.lower() for name in _palomar_theorem_set(palomar_entries)}
    palomar_arxiv_ids = _palomar_arxiv_ids(palomar_entries)
    normalized_erdos = {
        str(k).strip(): str(v).strip()
        for k, v in (erdos_statuses or {}).items()
        if str(k).strip() and str(v).strip()
    }
    rows_by_id = {}
    seen_lower_ids = set()

    def record(pid, collection, title, area, url, source_registry=REGISTRY):
        pid = _clean_text(pid)
        if not pid:
            return
        aliases = _external_id_aliases(pid)
        if not aliases or any(alias in seen_lower_ids for alias in aliases):
            return
        norm_lower = aliases[0]
        status = ""
        for alias in aliases:
            status = _prefer_status(status, override_by_id.get(alias, ""))
        if norm_lower.startswith("arxiv-"):
            arxiv_num = norm_lower[len("arxiv-"):].strip()
            if arxiv_num:
                if status != "solved" and override_haystacks:
                    pat = re.compile(rf"(?<!\d){re.escape(arxiv_num)}(?!\d)")
                    for ov_status, text in override_haystacks:
                        if pat.search(text):
                            status = _prefer_status(status, ov_status)
                if arxiv_num in palomar_arxiv_ids:
                    status = _prefer_status(status, "solved")
        elif norm_lower.startswith("erdos-") and normalized_erdos:
            erdos_num = norm_lower[len("erdos-"):].strip()
            if erdos_num.isdigit():
                status = _prefer_status(status, normalized_erdos.get(erdos_num, ""))
        if any(alias in normalized_open_prs_lower for alias in aliases):
            status = _prefer_status(status, "claimed")
        if any(
            alias in normalized_proofs_lower
            or alias in normalized_settled_lower
            or alias in palomar_theorems_lower
            for alias in aliases
        ):
            status = _prefer_status(status, "solved")
        for alias in aliases:
            seen_lower_ids.add(alias)
        rows_by_id[pid] = {
            "id": pid,
            "collection": _clean_text(collection) or "Other",
            "title": _clean_text(title) or pid,
            "area": _clean_text(area),
            "url": _clean_text(url),
            "oma_override": status,
            "source_registry": _clean_text(source_registry) or REGISTRY,
            "local_status": lookup_local_status(local_status_index, pid),
        }

    extra_problems = extra_data.get("problems", []) if isinstance(extra_data, dict) else (extra_data or [])
    for item in extra_problems:
        if isinstance(item, dict):
            record(
                item.get("id"),
                item.get("source") or "Other",
                item.get("title") or item.get("id"),
                _primary_area(item),
                item.get("ref") or "",
            )

    for item in curated_data or []:
        if isinstance(item, dict):
            record(
                item.get("id"),
                "Curated conjectures",
                item.get("title") or item.get("id"),
                _primary_area(item),
                item.get("ref") or "",
            )

    # Live MathOverflow open-problems feed takes precedence over static dumps on duplicate mo-<qid>.
    for item in live_mo_entries or ():
        if isinstance(item, dict):
            record(
                item.get("id"),
                item.get("collection") or LIVE_MO_COLLECTION,
                item.get("title") or item.get("id"),
                item.get("area") or _primary_tag(item.get("tags")),
                item.get("url") or "",
                source_registry=item.get("source_registry") or LIVE_MO_SOURCE_REGISTRY,
            )

    # Live arXiv recent open problems take precedence over static extra2.json arXiv abstracts.
    for item in arxiv_entries or ():
        if isinstance(item, dict):
            raw_pid = _clean_text(item.get("id"))
            if raw_pid and not raw_pid.lower().startswith("arxiv-"):
                clean_num = _normalize_arxiv_id(raw_pid)
                raw_pid = f"arxiv-{clean_num.lower()}" if clean_num else ""
            url = item.get("url") or (
                f"https://arxiv.org/abs/{raw_pid[len('arxiv-'):]}" if raw_pid.startswith("arxiv-") else ""
            )
            record(
                raw_pid,
                item.get("collection") or ARXIV_COLLECTION,
                item.get("title") or raw_pid,
                item.get("area") or "",
                url,
                source_registry=item.get("source_registry") or ARXIV_SOURCE_REGISTRY,
            )

    # OMA extra2.json curated non-OEIS collections (OEIS long tail is summarized in collections.csv).
    extra2_arxiv_candidates = []
    for item in _iter_extra2_items(extra2_data):
        source = item["source"]
        if source == OMA_OEIS_COLLECTION:
            continue
        if source == OMA_EXTRA2_ARXIV_COLLECTION:
            extra2_arxiv_candidates.append(item)
            continue
        record(item["id"], source, item["title"], item["area"], item["url"], source_registry=REGISTRY)

    if extra2_arxiv_candidates:
        unseen_extra2_arxiv = [
            item
            for item in extra2_arxiv_candidates
            if not any(alias in seen_lower_ids for alias in _external_id_aliases(item["id"]))
        ]
        selected_extra2_arxiv = _round_robin_items(
            unseen_extra2_arxiv,
            key_fn=lambda item: item["area"] or "Other",
            limit=extra2_arxiv_limit,
        )
        for item in selected_extra2_arxiv:
            record(
                item["id"],
                OMA_EXTRA2_ARXIV_COLLECTION,
                item["title"],
                item["area"],
                item["url"],
                source_registry=REGISTRY,
            )

    if stackexchange_limit and stackexchange_limit > 0:
        mo_open = [
            item
            for item in (stackexchange_data or [])
            if isinstance(item, dict) and item.get("site") == "mathoverflow" and not item.get("accepted")
        ]
        mo_open.sort(key=lambda item: (-int(item.get("score") or 0), int(item.get("id") or 0)))
        for item in mo_open[:stackexchange_limit]:
            record(
                f"mo-{item.get('id')}",
                "MathOverflow (top open)",
                item.get("title") or f"MathOverflow {item.get('id')}",
                _primary_tag(item.get("tags")),
                item.get("link") or "",
            )

    if mathse_limit and mathse_limit > 0:
        mse_open = [
            item
            for item in (stackexchange_data or [])
            if isinstance(item, dict)
            and item.get("site") in ("math", "math.stackexchange")
            and not item.get("accepted")
        ]
        mse_open.sort(key=lambda item: (-int(item.get("score") or 0), int(item.get("id") or 0)))
        for item in mse_open[:mathse_limit]:
            record(
                f"mse-{item.get('id')}",
                MATHSE_TOP_COLLECTION,
                item.get("title") or f"Math.SE {item.get('id')}",
                _primary_tag(item.get("tags")),
                item.get("link") or "",
            )

    for item in aimpl_entries or ():
        if isinstance(item, dict):
            record(
                item.get("id"),
                item.get("collection") or AIMPL_COLLECTION,
                item.get("title") or item.get("id"),
                item.get("area") or "",
                item.get("url") or "",
                source_registry=item.get("source_registry") or AIMPL_SOURCE_REGISTRY,
            )

    if hexagon_works:
        hex_candidates = []
        for work in hexagon_works:
            if not isinstance(work, dict):
                continue
            arxiv_id = _clean_text(work.get("arxiv_id"))
            if arxiv_id and any(alias in seen_lower_ids for alias in _external_id_aliases(f"arxiv-{arxiv_id}")):
                continue
            title = _clean_text(work.get("title"))
            abstract = _clean_text(work.get("abstract"))
            if not title or not _arxiv_poses_open_problem(title, abstract):
                continue
            hex_candidates.append(work)
        selected_hex = _round_robin_items(
            hex_candidates,
            key_fn=lambda w: _clean_text(w.get("subject")) or "Other",
            limit=hexagon_open_limit,
        )
        for work in selected_hex:
            record(
                work.get("id") or f"hexagon-{work.get('identifier')}",
                HEXAGON_COLLECTION,
                work.get("title") or work.get("id"),
                work.get("subject") or "",
                work.get("url") or "",
                source_registry=HEXAGON_SOURCE_REGISTRY,
            )

    return sorted(rows_by_id.values(), key=lambda row: (row["collection"], row["id"]))


def summarize_collections(fc_open_now, fc_flagged, external_rows, extra_summaries=()):
    """Build per-collection summary rows combining Formal Conjectures and external collections."""
    rows = [
        {
            "collection": "google-deepmind/formal-conjectures",
            "registry": "google-deepmind/formal-conjectures",
            "formalized": "Yes",
            "open_count": fc_open_now,
            "claimed_or_solved": fc_flagged if isinstance(fc_flagged, int) else "",
            "unflagged_open": (fc_open_now - fc_flagged) if isinstance(fc_flagged, int) else "",
            "link": COLLECTION_LINKS["google-deepmind/formal-conjectures"],
        }
    ]
    by_collection = collections.defaultdict(list)
    for row in external_rows:
        by_collection[row["collection"]].append(row)

    ext_summaries = []
    seen_names = set()
    for name, items in by_collection.items():
        seen_names.add(name)
        flagged = sum(1 for item in items if item.get("oma_override") in ("claimed", "solved"))
        registry = next((item.get("source_registry") for item in items if item.get("source_registry")), REGISTRY)
        ext_summaries.append(
            {
                "collection": name,
                "registry": registry,
                "formalized": "No",
                "open_count": len(items),
                "claimed_or_solved": flagged,
                "unflagged_open": len(items) - flagged,
                "link": COLLECTION_LINKS.get(name, f"https://github.com/{REGISTRY}"),
            }
        )
    for extra_row in extra_summaries or ():
        if isinstance(extra_row, dict) and extra_row.get("collection") and extra_row["collection"] not in seen_names:
            seen_names.add(extra_row["collection"])
            ext_summaries.append(extra_row)
    ext_summaries.sort(key=lambda row: (-int(row["open_count"]), row["collection"]))
    return rows + ext_summaries


def build_external_collections(
    out,
    oma_cache,
    fc_open_now,
    fc_flagged,
    stackexchange_limit=DEFAULT_STACKEXCHANGE_LIMIT,
    sync=True,
    open_pr_names=None,
    palomar_entries=None,
    palomar_cache=None,
    include_arxiv=None,
    arxiv_entries=None,
    settled_names=None,
    erdos_statuses=None,
    erdos_cache=None,
    local_status_index=None,
    mathse_limit=DEFAULT_MATHSE_LIMIT,
    include_live_venues=None,
    aimpl_entries=None,
    live_mo_entries=None,
    hexagon_works=None,
    kourovka_status=None,
    hexagon_counts_out=None,
    venue_health_out=None,
):
    """Sync OMA data files, load broad public venues, write external-targets.csv and collections.csv."""
    out = Path(out)
    if sync:
        sync_oma_cache(oma_cache)
    data_dir = Path(oma_cache) / "data"
    extra_data = json.loads((data_dir / "extra.json").read_text(encoding="utf-8"))
    curated_data = json.loads((data_dir / "sources" / "curated.json").read_text(encoding="utf-8"))
    stackexchange_data = json.loads((data_dir / "sources" / "stackexchange.json").read_text(encoding="utf-8"))
    extra2_data = load_oma_extra2(oma_cache=oma_cache)
    statement_ids = load_oma_statements(oma_cache=oma_cache)
    placeholder_names = load_oma_placeholders(oma_cache=oma_cache)
    cleared_names = load_oma_elsewhere_cleared(oma_cache=oma_cache)
    override_entries = load_oma_status_overrides(oma_cache=oma_cache)
    proof_names = load_oma_proof_names(oma_cache=oma_cache)
    if settled_names is None:
        settled_names = load_oma_settled_elsewhere(oma_cache=oma_cache)
    if open_pr_names is None:
        open_pr_names = load_oma_open_pr_names() if sync else ()
    if palomar_entries is None:
        palomar_entries = load_palomar_results(palomar_cache=palomar_cache) if sync else ()
    if erdos_statuses is None:
        erdos_statuses = (
            load_erdos_problem_statuses(erdos_cache=erdos_cache, venue_health_out=venue_health_out) if sync else {}
        )

    existing_ext = read_csv(out / "external-targets.csv")
    want_arxiv = bool(sync) if include_arxiv is None else bool(include_arxiv)
    want_live = bool(sync) if include_live_venues is None else bool(include_live_venues)

    if arxiv_entries is None:
        if want_arxiv:
            existing_arxiv = [row for row in existing_ext if row.get("collection") == ARXIV_COLLECTION]
            arxiv_entries = load_arxiv_open_problems(
                fallback_rows=existing_arxiv,
                venue_health_out=venue_health_out,
            )
        else:
            arxiv_entries = ()

    if aimpl_entries is None:
        if want_live:
            aimpl_res = fetch_aimpl_lists()
            if aimpl_res.status in ("ok", "fallback_ok"):
                aimpl_entries = aimpl_res.items
                if venue_health_out is not None:
                    venue_health_out["aimpl"] = {
                        "status": aimpl_res.status,
                        "backend": aimpl_res.backend,
                        "error": aimpl_res.error,
                    }
            else:
                aimpl_entries = [row for row in existing_ext if row.get("collection") == AIMPL_COLLECTION]
                if venue_health_out is not None:
                    venue_health_out["aimpl"] = {
                        "status": "stale_cache" if aimpl_entries else aimpl_res.status,
                        "backend": "stale_csv" if aimpl_entries else aimpl_res.backend,
                        "error": aimpl_res.error,
                    }
        else:
            aimpl_entries = ()

    if live_mo_entries is None:
        if want_live:
            mo_res = fetch_mathoverflow_open_problems()
            if mo_res.status in ("ok", "fallback_ok"):
                live_mo_entries = mo_res.items
                if venue_health_out is not None:
                    venue_health_out["mathoverflow_live"] = {
                        "status": mo_res.status,
                        "backend": mo_res.backend,
                        "error": mo_res.error,
                    }
            else:
                live_mo_entries = [row for row in existing_ext if row.get("collection") == LIVE_MO_COLLECTION]
                if venue_health_out is not None:
                    venue_health_out["mathoverflow_live"] = {
                        "status": "stale_cache" if live_mo_entries else mo_res.status,
                        "backend": "stale_csv" if live_mo_entries else mo_res.backend,
                        "error": mo_res.error,
                    }
        else:
            live_mo_entries = ()

    if hexagon_works is None:
        if want_live:
            hex_res = fetch_hexagon_works()
            if hex_res.status in ("ok", "fallback_ok"):
                hexagon_works = hex_res.items
                if venue_health_out is not None:
                    venue_health_out["hexagon_works"] = {
                        "status": hex_res.status,
                        "backend": hex_res.backend,
                        "error": hex_res.error,
                    }
            else:
                hexagon_works = ()
                if venue_health_out is not None:
                    venue_health_out["hexagon_works"] = {
                        "status": hex_res.status,
                        "backend": hex_res.backend,
                        "error": hex_res.error,
                    }
        else:
            hexagon_works = ()

    if kourovka_status is None and want_live:
        k_res = fetch_kourovka_status()
        if venue_health_out is not None:
            venue_health_out["kourovka"] = {
                "status": k_res.status,
                "backend": k_res.backend,
                "error": k_res.error,
            }
        kourovka_status = k_res.items[0] if k_res.status in ("ok", "fallback_ok") and k_res.items else None

    if hexagon_counts_out is not None and hexagon_works:
        hexagon_counts_out.clear()
        hexagon_counts_out.update(count_hexagon_works_by_field(hexagon_works))

    external_rows = extract_external_targets(
        extra_data,
        curated_data,
        stackexchange_data,
        override_entries=override_entries,
        proof_names=proof_names,
        open_pr_names=open_pr_names,
        palomar_entries=palomar_entries,
        arxiv_entries=arxiv_entries,
        stackexchange_limit=stackexchange_limit,
        settled_names=settled_names,
        erdos_statuses=erdos_statuses,
        local_status_index=local_status_index,
        extra2_data=extra2_data,
        aimpl_entries=aimpl_entries,
        live_mo_entries=live_mo_entries,
        hexagon_works=hexagon_works,
        mathse_limit=mathse_limit,
        cleared_names=cleared_names,
    )

    oeis_total, oeis_flagged, extra2_arxiv_total = summarize_extra2_oeis(
        extra2_data,
        override_entries=override_entries,
        proof_names=proof_names,
        settled_names=settled_names,
        open_pr_names=open_pr_names,
    )
    extra_collection_summaries = []
    if oeis_total > 0:
        extra_collection_summaries.append(
            {
                "collection": OMA_OEIS_COLLECTION,
                "registry": REGISTRY,
                "formalized": "No",
                "open_count": oeis_total,
                "claimed_or_solved": oeis_flagged,
                "unflagged_open": max(0, oeis_total - oeis_flagged),
                "link": COLLECTION_LINKS[OMA_OEIS_COLLECTION],
            }
        )
    if hexagon_works and not any(row["collection"] == HEXAGON_COLLECTION for row in external_rows):
        extra_collection_summaries.append(
            {
                "collection": HEXAGON_COLLECTION,
                "registry": HEXAGON_SOURCE_REGISTRY,
                "formalized": "No",
                "open_count": 0,
                "claimed_or_solved": 0,
                "unflagged_open": 0,
                "link": COLLECTION_LINKS[HEXAGON_COLLECTION],
            }
        )
    collection_rows = summarize_collections(
        fc_open_now,
        fc_flagged,
        external_rows,
        extra_summaries=extra_collection_summaries,
    )

    with (out / "external-targets.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, EXTERNAL_TARGET_FIELDS, lineterminator="\n")
        w.writeheader()
        w.writerows(external_rows)

    with (out / "collections.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, COLLECTION_FIELDS, lineterminator="\n")
        w.writeheader()
        w.writerows(collection_rows)

    ext_collections = [row for row in collection_rows if row["formalized"] == "No"]
    ext_unflagged = sum(1 for row in external_rows if row.get("oma_override") not in ("claimed", "solved"))
    figures = [
        ["external_collections", REGISTRY, len(ext_collections), ""],
        ["external_targets", REGISTRY, len(external_rows), ""],
        ["external_unflagged", REGISTRY, ext_unflagged, ""],
    ]
    if oeis_total > 0:
        figures.append(["oma_oeis_conjectures", REGISTRY, oeis_total, ""])
    if extra2_arxiv_total > 0:
        figures.append(["oma_extra2_arxiv_total", REGISTRY, extra2_arxiv_total, ""])
    if statement_ids:
        ext_formalized = sum(
            1
            for row in external_rows
            if any(alias in statement_ids for alias in _external_id_aliases(row["id"]))
        )
        figures.append(["oma_formalized_statements", REGISTRY, len(statement_ids), ""])
        figures.append(["external_targets_oma_formalized", REGISTRY, ext_formalized, ""])
    if placeholder_names:
        figures.append(["oma_placeholders", REGISTRY, len(placeholder_names), ""])
    if cleared_names:
        figures.append(["oma_elsewhere_cleared", REGISTRY, len(cleared_names), ""])
    if hexagon_works:
        hex_total = next(
            (w.get("registry_total") for w in hexagon_works if isinstance(w, dict) and isinstance(w.get("registry_total"), int)),
            len(hexagon_works),
        )
        figures.append(["hexagon_works_total", HEXAGON_SOURCE_REGISTRY, hex_total, ""])
        figures.append(["hexagon_works_indexed", HEXAGON_SOURCE_REGISTRY, len(hexagon_works), ""])
    if isinstance(kourovka_status, dict) and kourovka_status.get("version"):
        figures.append(
            [
                "kourovka_edition_version",
                "Kourovka Notebook (arXiv:1401.0300)",
                kourovka_status["version"],
                kourovka_status.get("updated", ""),
            ]
        )

    totals = {
        "external_targets": len(external_rows),
        "external_unflagged": ext_unflagged,
    }
    return figures, totals


SEARCH_PAUSE = 7  # seconds between keys: GitHub allows ten code searches a minute
RATE_LIMIT_WAIT = 65  # seconds before a search that GitHub refused for its rate limit is tried again


def _is_github_rate_limited(venue):
    """Return True only when a GitHub venue reports rate limiting (never OpenAlex/DataCite/Zenodo)."""
    name = str(getattr(venue, "venue", "") or "")
    error = str(getattr(venue, "error", "") or "").lower()
    is_github = name.startswith("github") or name == "upstream_prs_issues"
    return is_github and "rate-limited" in error


def select_mention_keys(all_keys, coverage_rows=(), limit=None):
    """Select up to limit keys, prioritizing unchecked keys first, then incomplete, then oldest checked."""
    ordered = list(dict.fromkeys(all_keys))
    if limit is None or limit <= 0 or len(ordered) <= limit:
        return ordered
    by_key = collections.defaultdict(list)
    for row in coverage_rows or ():
        key = row.get("key")
        if key:
            by_key[key].append(row)

    def sort_key(pair):
        idx, key = pair
        entries = by_key.get(key)
        if not entries:
            return (0, "", idx)
        oldest = min((str(r.get("checked_at") or "") for r in entries), default="")
        if any(str(r.get("status") or "") != "ok" for r in entries):
            return (1, oldest, idx)
        return (2, oldest, idx)

    ranked = sorted(enumerate(ordered), key=sort_key)
    return [key for _, key in ranked[:limit]]


def mentions(keys, previous=(), sleep=time.sleep):
    sys.path.insert(0, str(ROOT))
    from tools.check_prior_art import run_prior_art_check

    origin = re.sub(r"^.*github\.com[:/]|\.git$", "", git(ROOT, "remote", "get-url", "origin"))
    rows, coverage = {}, {}
    pending = [(key, 0) for key in keys]
    for count, (key, attempt) in enumerate(pending):
        if count:
            sleep(SEARCH_PAUSE)
        report = run_prior_art_check(queries=[key], excluded_repos=[origin])
        if attempt < 2 and any(_is_github_rate_limited(venue) for venue in report.venues):
            sleep(RATE_LIMIT_WAIT)
            pending.append((key, attempt + 1))
        for venue in report.venues:
            coverage[key, venue.venue] = dict(key=key, venue=venue.venue, status=venue.status,
                                             checked_at=report.checked_at)
            for hit in venue.hits:
                match = re.match(r"https://github\.com/([^/]+/[^/]+)", hit.url)
                where = match.group(1) if match else venue.venue
                if where.split("/")[-1] == key:
                    continue
                rows[key, venue.venue, hit.url] = dict(
                    key=key, where=where, title=re.sub(r"\s+", " ", hit.title).strip(), date=hit.date or "",
                    link=hit.url, venue=venue.venue, checked_at=report.checked_at,
                )

    incomplete_keys = {key for (key, _), row in coverage.items() if row["status"] != "ok"}
    fresh_links = {(key, link) for key, _, link in rows}
    for row in previous:
        key, venue, link = row["key"], row.get("venue", ""), row["link"]
        if venue:
            state = coverage.get((key, venue))
            keep = state is not None and state["status"] != "ok"
        else:
            # Older CSVs lack venue provenance. Keep their links through an incomplete search.
            keep = key in incomplete_keys and (key, link) not in fresh_links
        if keep:
            rows.setdefault((key, venue, link), row)

    return [rows[key] for key in sorted(rows)], [coverage[key] for key in sorted(coverage)]


def venue_health_figures(venue_health, since=""):
    """Format structured venue health telemetry rows for sources.csv."""
    if not venue_health:
        return []
    ok_count = sum(1 for info in venue_health.values() if info.get("status") == "ok")
    fallback_count = sum(1 for info in venue_health.values() if info.get("status") == "fallback_ok")
    degraded_count = sum(
        1 for info in venue_health.values() if info.get("status") not in ("ok", "fallback_ok")
    )
    rows = [
        ["venue_health_ok", "Venues", ok_count, since],
        ["venue_health_fallback", "Venues", fallback_count, since],
        ["venue_health_degraded", "Venues", degraded_count, since],
    ]
    for name in sorted(venue_health):
        info = venue_health[name]
        rows.append(
            [
                f"venue_status_{name}",
                info.get("backend") or name,
                info.get("status") or "error",
                since,
            ]
        )
    return rows


def build_frontiers_layer(
    out,
    *,
    run_live=False,
    famous_path=FAMOUS_CURATED_PATH,
    excluded_path=EXCLUDED_CLAIMS_PATH,
    overlay_targets=True,
    openalex_fetcher=None,
    arxiv_fetcher=None,
    zenodo_fetcher=None,
    hexagon_fetcher=None,
    venue_health_out=None,
    sleep=None,
    now=None,
):
    """Build excluded-and-claims.csv and famous-frontiers.csv and overlay local_status on targets."""
    out = Path(out)
    excluded_entries = load_excluded_and_claims(excluded_path)
    local_index = build_local_status_index(excluded_entries)
    write_excluded_and_claims_csv(out / "excluded-and-claims.csv", excluded_entries)

    famous_entries = load_famous_frontiers(famous_path)
    previous_rows = read_csv(out / "famous-frontiers.csv")
    mentions_rows = read_csv(out / "mentions.csv")
    flips_rows = read_csv(out / "flips.csv")
    snapshot_rows = read_csv(out / "snapshot.csv")
    snapshot_date = next(
        (row.get("date", "") for row in snapshot_rows if row.get("snapshot") == "now"),
        "",
    )
    famous_rows = check_frontiers_drift(
        famous_entries,
        run_live=run_live,
        previous_rows=previous_rows,
        local_status_index=local_index,
        mentions_rows=mentions_rows,
        flips_rows=flips_rows,
        snapshot_date=snapshot_date,
        openalex_fetcher=openalex_fetcher,
        arxiv_fetcher=arxiv_fetcher,
        zenodo_fetcher=zenodo_fetcher,
        hexagon_fetcher=hexagon_fetcher,
        venue_health_out=venue_health_out,
        sleep=sleep,
        now=now,
    )
    write_famous_frontiers_csv(out / "famous-frontiers.csv", famous_rows)

    if overlay_targets:
        overlay_local_status_on_csv(out / "targets.csv", "declaration", local_index, TARGET_BASE_FIELDS)
        overlay_local_status_on_csv(out / "external-targets.csv", "id", local_index, EXTERNAL_TARGET_BASE_FIELDS)

    drift_count = sum(1 for row in famous_rows if row["drift_status"] == "drift_detected")
    claims_count = sum(1 for entry in excluded_entries if entry.category == "claimed")
    traps_count = sum(1 for entry in excluded_entries if entry.category != "claimed")
    figures = [
        ["famous_frontiers_tracked", "Curated frontiers", len(famous_rows), ""],
        ["famous_frontiers_drift", "Curated frontiers", drift_count, ""],
        ["local_claims_active", "Truth Mines", claims_count, ""],
        ["local_traps_excluded", "Truth Mines", traps_count, ""],
    ]
    totals = {
        "famous_frontiers": len(famous_rows),
        "famous_frontiers_drift": drift_count,
        "local_claims": claims_count,
        "local_traps": traps_count,
    }
    return figures, totals, local_index


def build_landscape_layer(out, *, hexagon_counts=None):
    """Build 30-field data/landscape.csv from current output CSVs and return summary metrics."""
    out = Path(out)
    rows = build_landscape_rows(
        targets_rows=read_csv(out / "targets.csv"),
        external_rows=read_csv(out / "external-targets.csv"),
        famous_rows=read_csv(out / "famous-frontiers.csv"),
        ours_rows=read_csv(out / "ours.csv"),
        hexagon_counts=hexagon_counts,
        previous_landscape_rows=read_csv(out / "landscape.csv"),
    )
    write_landscape_csv(out / "landscape.csv", rows)
    covered = sum(1 for r in rows if r["coverage_tier"] != "blind_spot")
    blind_spots = sum(1 for r in rows if r["coverage_tier"] == "blind_spot")
    high_tier = sum(1 for r in rows if r["coverage_tier"] == "high")
    figures = [
        ["landscape_fields_covered", "Landscape (30 math.* fields)", covered, ""],
        ["landscape_fields_high", "Landscape (30 math.* fields)", high_tier, ""],
        ["landscape_blind_spots", "Landscape (30 math.* fields)", blind_spots, ""],
    ]
    totals = {
        "landscape_fields_covered": covered,
        "landscape_blind_spots": blind_spots,
    }
    return figures, totals


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--days", type=int, default=30, help="Length of the window in days.")
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache" / "truth-mines" / "formal-conjectures")
    parser.add_argument("--oma-cache", type=Path, default=None,
                        help="Cache directory for the sparse checkout of lefttosolve2/open-math-agents.")
    parser.add_argument("--out", type=Path, default=Path(__file__).parent / "data")
    parser.add_argument("--famous-frontiers", type=Path, default=FAMOUS_CURATED_PATH,
                        help="Curated famous-frontiers.csv source file.")
    parser.add_argument("--excluded-claims", type=Path, default=EXCLUDED_CLAIMS_PATH,
                        help="Curated excluded-and-claims.csv source file.")
    parser.add_argument("--pull-requests", action="store_true", help="Count recent pull requests by area with gh.")
    parser.add_argument("--repositories", type=int, default=0, metavar="N",
                        help="List the N most starred Lean repositories created in the window with gh.")
    parser.add_argument("--targets", action="store_true",
                        help="List every open statement with the open pull requests aimed at its file.")
    parser.add_argument("--external-targets", action="store_true",
                        help="Track non-Formal-Conjectures open-problem collections from OMA, AIMPL, MathOverflow, HexagonMath, and arXiv.")
    parser.add_argument("--stackexchange-limit", type=int, default=DEFAULT_STACKEXCHANGE_LIMIT, metavar="N",
                        help="Maximum number of top unaccepted MathOverflow questions from stackexchange.json to include.")
    parser.add_argument("--mathse-limit", type=int, default=DEFAULT_MATHSE_LIMIT, metavar="N",
                        help="Maximum number of top unaccepted Math.SE questions from stackexchange.json to include.")
    parser.add_argument("--mentions-limit", type=int, default=None, metavar="N",
                        help="Optional cap on search keys refreshed during --mentions / --mentions-only (prioritizes unchecked/incomplete).")
    search = parser.add_mutually_exclusive_group()
    search.add_argument("--mentions", action="store_true",
                        help="Search public venues for the search keys of this library's questions.")
    search.add_argument("--mentions-only", action="store_true",
                        help="Refresh outside links and search coverage without rebuilding the other layers.")
    search.add_argument("--ours-only", action="store_true",
                        help="Refresh Truth Mines questions, curated frontiers, exclusions, landscape, and local_status overlays without network calls.")
    parser.add_argument("--drift", action="store_true",
                        help="Query OpenAlex/Crossref, DataCite/arXiv, Zenodo, and HexagonMath for strictly newer results on curated famous frontiers.")
    parser.add_argument("--sources", action="store_true",
                        help="Ask GitHub and the Palomar registry how much the two registries hold.")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    other_layers = args.pull_requests or args.repositories or args.targets or args.external_targets or args.sources
    if args.mentions_only and other_layers:
        parser.error("--mentions-only cannot refresh the other layers")
    if args.ours_only and other_layers:
        parser.error("--ours-only cannot refresh the other layers")

    excluded_entries = load_excluded_and_claims(args.excluded_claims)
    local_index = build_local_status_index(excluded_entries)
    venue_health = {}
    hexagon_counts = None

    preserved_health_figures = []
    if args.mentions_only or args.ours_only:
        drop_prefixes = ("own_", "famous_", "local_", "landscape_", "venue_health_", "venue_status_drift_")
        figures = []
        for row in read_csv(args.out / "sources.csv"):
            measure = row["measure"]
            entry = [measure, row["source"], row["value"], row["since"]]
            if not measure.startswith(drop_prefixes):
                figures.append(entry)
            elif not args.drift and measure.startswith(("venue_health_", "venue_status_drift_")):
                preserved_health_figures.append(entry)
        totals = {row["metric"]: int(row["value"]) for row in read_csv(args.out / "totals.csv")}
        summary = {}
    else:
        hexagon_counts = {}
        figures, totals, summary = build_collection(
            args,
            local_status_index=local_index,
            hexagon_counts_out=hexagon_counts,
            venue_health_out=venue_health,
        )
        if not hexagon_counts:
            hexagon_counts = None

    links, question_figures = build_questions(
        args.out,
        refresh=args.mentions or args.mentions_only,
        mentions_limit=args.mentions_limit,
    )
    frontier_figures, frontier_totals, _ = build_frontiers_layer(
        args.out,
        run_live=args.drift,
        famous_path=args.famous_frontiers,
        excluded_path=args.excluded_claims,
        overlay_targets=True,
        venue_health_out=venue_health if args.drift else None,
    )
    landscape_figures, landscape_totals = build_landscape_layer(
        args.out,
        hexagon_counts=hexagon_counts,
    )
    today = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    health_figures = venue_health_figures(venue_health, since=today) if venue_health else preserved_health_figures
    with (args.out / "sources.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["measure", "source", "value", "since"])
        w.writerows(figures + frontier_figures + landscape_figures + health_figures + question_figures)
    totals.update(frontier_totals)
    totals.update(landscape_totals)
    totals.update(check_missed_cases(args.out, links))
    with (args.out / "totals.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["metric", "value"])
        w.writerows(totals.items())
    print(json.dumps({**summary, "totals": totals}))


def build_collection(args, local_status_index=None, hexagon_counts_out=None, venue_health_out=None):
    tool = Path(__file__).resolve().parents[1] / "tools" / "index_formal_conjectures.py"

    if not args.cache.exists():
        args.cache.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "-q", UPSTREAM, str(args.cache)], check=True)
    git(args.cache, "fetch", "-q", "origin")
    git(args.cache, "checkout", "-q", "origin/HEAD")
    new = git(args.cache, "rev-parse", "HEAD")
    new_date = datetime.datetime.fromisoformat(git(args.cache, "log", "-1", "--format=%cI", new))
    since = (new_date - datetime.timedelta(days=args.days)).astimezone(datetime.timezone.utc)
    old = git(args.cache, "rev-list", "-1", f"--before={since.isoformat()}", new)
    old_date = git(args.cache, "log", "-1", "--format=%cI", old)

    tree = args.cache.parent / "formal-conjectures-then"
    if tree.exists():
        git(args.cache, "worktree", "remove", "--force", str(tree))
    git(args.cache, "worktree", "add", "-f", "-q", str(tree), old)
    scratch = args.cache.parent
    now = index(tool, args.cache, scratch / "now.jsonl")
    then = index(tool, tree, scratch / "then.jsonl")

    def tally(records):
        counts = collections.Counter()
        for r in records.values():
            if r["category"] in (OPEN, SOLVED):
                counts[(r["source"], r["category"])] += 1
        return counts

    count_now, count_then = tally(now), tally(then)
    flips = sorted((r for n, r in now.items() if n in then and then[n]["category"] == OPEN and r["category"] == SOLVED),
                   key=lambda r: (r["source"], r["declaration"]))
    reopened = sum(1 for n, r in now.items() if n in then and then[n]["category"] == SOLVED and r["category"] == OPEN)
    totals = {
        "open_then": sum(v for (_, c), v in count_then.items() if c == OPEN),
        "open_now": sum(v for (_, c), v in count_now.items() if c == OPEN),
        "solved_then": sum(v for (_, c), v in count_then.items() if c == SOLVED),
        "solved_now": sum(v for (_, c), v in count_now.items() if c == SOLVED),
        "flipped": len(flips),
        "reopened": reopened,
        "new_open": sum(1 for n, r in now.items() if n not in then and r["category"] == OPEN),
        "new_solved": sum(1 for n, r in now.items() if n not in then and r["category"] == SOLVED),
    }
    oma_cache = args.oma_cache or (args.cache.parent / "open-math-agents")
    palomar_cache = args.cache.parent / "palomar-results.json"
    erdos_cache = args.cache.parent / "erdos-problems.yaml"
    open_pr_names = set()
    palomar_entries = []
    erdos_statuses = {}
    if args.external_targets or args.targets:
        sync_oma_cache(oma_cache)
        open_pr_names = load_oma_open_pr_names()
        palomar_entries = load_palomar_results(palomar_cache=palomar_cache)
        erdos_statuses = load_erdos_problem_statuses(
            erdos_cache=erdos_cache,
            venue_health_out=venue_health_out,
        )

    unaimed_by_area = {}
    issues_by_area = {}
    fc_flagged = None
    if args.targets:
        aimed = aimed_pull_requests()
        open_now = sorted((r for r in now.values() if r["category"] == OPEN), key=lambda r: (r["source"], r["declaration"]))
        issues_map = aimed_issues(open_now)
        oma_map = oma_status_overrides(
            open_now,
            oma_cache=oma_cache if oma_cache.exists() else None,
            palomar_entries=palomar_entries,
            open_pr_names=open_pr_names,
            erdos_statuses=erdos_statuses,
        )
        fc_flagged = sum(1 for status in oma_map.values() if status in ("claimed", "solved"))
        with open(args.out / "targets.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(list(TARGET_FIELDS))
            for r in open_now:
                decl = r["declaration"]
                w.writerow([decl, r["source"], r["path"], "No" if decl in then else "Yes",
                            aimed[r["path"]], issues_map.get(decl, 0), oma_map.get(decl, ""),
                            lookup_local_status(local_status_index, decl)])
        unaimed_by_area = collections.Counter(r["source"] for r in open_now if not aimed[r["path"]])
        issues_by_area = collections.Counter(r["source"] for r in open_now if issues_map.get(r["declaration"], 0) > 0)
        totals["open_unaimed"] = sum(unaimed_by_area.values())
        totals["new_open_unaimed"] = sum(1 for r in open_now if not aimed[r["path"]] and r["declaration"] not in then)
        totals["open_with_issue"] = sum(issues_by_area.values())
        totals["open_without_pr_or_issue"] = sum(
            1 for r in open_now if not aimed[r["path"]] and not issues_map.get(r["declaration"], 0)
        )
    elif (args.out / "targets.csv").is_file():
        existing_targets = read_csv(args.out / "targets.csv")
        if existing_targets:
            fc_flagged = sum(1 for r in existing_targets if r.get("oma_override") in ("claimed", "solved"))

    areas = sorted({a for a, _ in count_now} | {a for a, _ in count_then})
    flipped_by_area = collections.Counter(r["source"] for r in flips)
    with open(args.out / "areas.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["area", "open_then", "open_now", "solved_then", "solved_now", "flipped", "pull_requests", "unaimed", "open_issues"])
        for a in areas:
            prs = pull_requests(a, since.date().isoformat()) if args.pull_requests else ""
            w.writerow([a, count_then[(a, OPEN)], count_now[(a, OPEN)], count_then[(a, SOLVED)], count_now[(a, SOLVED)],
                        flipped_by_area[a], prs, unaimed_by_area.get(a, 0) if args.targets else "",
                        issues_by_area.get(a, 0) if args.targets else ""])

    with open(args.out / "flips.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["declaration", "area", "proof", "link"])
        hosts = collections.Counter()
        for r in flips:
            link = r.get("formal_proof") or ""
            hosts[proof_host(link)] += 1
            w.writerow([r["declaration"], r["source"], proof_host(link), link])

    window = since.date().isoformat()
    figures = [["collection_open", "google-deepmind/formal-conjectures", totals["open_now"], ""],
               ["collection_moved", "google-deepmind/formal-conjectures", totals["flipped"], window],
               ["palomar_moved", "Palomar registry", hosts["Palomar registry"], window]]
    repositories = []
    if args.repositories:
        repositories, created = new_repositories(window, args.repositories)
        with open(args.out / "repositories.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["name", "created", "stars", "description", "kind"])
            w.writerows(repositories)
        kinds = collections.Counter(r[4] for r in repositories)
        figures += [["repositories_created", "GitHub", created, window], ["repositories_listed", "GitHub", len(repositories), window]]
        figures += [[f"repositories_{k}", "GitHub", kinds[k], window] for k in ("other", "mirror", "software")]
    if args.sources:
        figures += registry_figures()
    if args.external_targets:
        ext_figures, ext_totals = build_external_collections(
            args.out,
            oma_cache,
            totals["open_now"],
            fc_flagged,
            stackexchange_limit=args.stackexchange_limit,
            mathse_limit=args.mathse_limit,
            sync=False,
            open_pr_names=open_pr_names,
            palomar_entries=palomar_entries,
            include_arxiv=True,
            include_live_venues=True,
            erdos_statuses=erdos_statuses,
            local_status_index=local_status_index,
            hexagon_counts_out=hexagon_counts_out,
            venue_health_out=venue_health_out,
        )
        figures += ext_figures
        totals.update(ext_totals)

    with (args.out / "snapshot.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["snapshot", "date", "commit"])
        w.writerow(["then", old_date[:10], old])
        w.writerow(["now", new_date.isoformat()[:10], new])
    return figures, totals, {"then": old, "now": new, "days": args.days}


def build_questions(out, refresh, mentions_limit=None):
    library = questions()
    mention_path = out / "mentions.csv"
    coverage_path = out / "mention-coverage.csv"
    outside, coverage = read_csv(mention_path), read_csv(coverage_path)
    if refresh:
        all_keys = list(dict.fromkeys(key for question in library for key in question["keys"]))
        selected_keys = select_mention_keys(all_keys, coverage, limit=mentions_limit)
        selected_set = set(selected_keys)
        if len(selected_set) == len(all_keys):
            outside, coverage = mentions(selected_keys, outside)
        else:
            prev_selected_outside = [row for row in outside if row.get("key") in selected_set]
            refreshed_outside, refreshed_coverage = mentions(selected_keys, prev_selected_outside)
            kept_outside = [row for row in outside if row.get("key") not in selected_set]
            kept_coverage = [row for row in coverage if row.get("key") not in selected_set]
            outside = sorted(
                kept_outside + refreshed_outside,
                key=lambda r: (r.get("key", ""), r.get("venue", ""), r.get("link", "")),
            )
            coverage = sorted(
                kept_coverage + refreshed_coverage,
                key=lambda r: (r.get("key", ""), r.get("venue", "")),
            )
        for path, fields, rows in ((mention_path, MENTION_FIELDS, outside), (coverage_path, COVERAGE_FIELDS, coverage)):
            with path.open("w", newline="", encoding="utf-8") as f:
                w = csv.DictWriter(f, fields)
                w.writeheader()
                w.writerows(rows)
    links = [row["link"] for row in outside]

    statuses = collections.defaultdict(set)
    for row in coverage:
        statuses[row["key"]].add(row["status"])
    with (out / "ours.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["question", "statement", "in_library", "search_terms", "mentions", "places", "search_coverage"])
        for q in library:
            hits = [row for row in outside if row["key"] in q["keys"]]
            if not any(key in statuses for key in q["keys"]):
                status = "Not checked"
            elif any(statuses.get(key) != {"ok"} for key in q["keys"]):
                status = "Incomplete"
            else:
                status = "Checked"
            w.writerow([q["question"], q["statement"], q["in_library"], "; ".join(q["keys"]), len({row["link"] for row in hits}),
                        "; ".join(sorted({row["where"] for row in hits})), status])
    figures = [["own_questions", "Truth Mines", len(library), ""],
               ["own_open", "Truth Mines", sum(q["in_library"] == "Open" for q in library), ""],
               ["own_mentions", "Truth Mines", len(set(links)), ""]]
    return links, figures


def check_missed_cases(out, links):
    shown = {
        "flips": {r["declaration"] for r in read_csv(out / "flips.csv")},
        "repositories": {r["name"] for r in read_csv(out / "repositories.csv") if r["kind"] == "other"},
        "famous_frontiers": {r["id"] for r in read_csv(out / "famous-frontiers.csv")},
    }
    cases = read_csv(Path(__file__).parent / "missed-cases.csv")
    caught = 0
    with (out / "recall.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["event", "date", "shown", "where"])
        for case in cases:
            if case["layer"] == "mentions":
                hit = next((link for link in links if case["key"] in link), None)
                caught += hit is not None
                w.writerow([case["event"], case["date"], "Yes" if hit else "No", hit or "Not in the data"])
            elif case["key"] in shown.get(case["layer"], set()):
                caught += 1
                w.writerow([case["event"], case["date"], "Yes", case["key"]])
            else:
                w.writerow([case["event"], case["date"], "No", "Not in the data"])
    return {"cases_shown": caught, "cases_total": len(cases)}


if __name__ == "__main__":
    main()
