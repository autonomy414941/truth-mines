"""Build the outside frontier map from the public places it watches.

Usage, from the repository root:

    python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --external-targets --mentions --sources

The map watches four places, and every figure it writes belongs to one of them.

1. The problem collection google-deepmind/formal-conjectures. The builder keeps a clone in --cache,
   indexes every tagged statement at the newest commit and at the last commit before the window,
   and writes what changed: snapshot.csv, totals.csv, areas.csv, flips.csv. With --pull-requests it
   counts, for each area, the pull requests opened in the window whose title names the area. With
   --targets it reads every open pull request with the files it touches and writes targets.csv:
   each open statement with the number of open pull requests aimed at its file. With
   --external-targets it also tracks non-Formal-Conjectures open-problem collections from
   lefttosolve2/open-math-agents (extra.json, curated conjectures, and top unaccepted MathOverflow
   questions) and writes collections.csv and external-targets.csv.
2. New Lean repositories on GitHub. With --repositories N it lists the N repositories created in
   the window that have the most stars, and marks copies of other repositories and software.
3. Two registries of solved problems. With --sources it asks GitHub and the Palomar registry how
   much they hold.
4. This library's own questions. The builder reads them from the Lean sources and writes
   ours.csv. With --mentions it searches public venues for their `search_keys` and writes
    mentions.csv and mention-coverage.csv. A failed search keeps its previous links and records
    the failure beside the results from other searches. Use --mentions-only to update this layer
    and the missed-case report without refreshing the other layers.

sources.csv gives the headline figures of the four places. missed-cases.csv lists events that
this project once failed to notice; the builder checks which of them the map now shows and
writes the answer to recall.csv. The steps that search GitHub need a signed-in `gh`.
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
from pathlib import Path

UPSTREAM = "https://github.com/google-deepmind/formal-conjectures"
OPEN, SOLVED = "research open", "research solved"
ROOT = Path(__file__).resolve().parents[1]
QUESTION = re.compile(r'(?:/--(?P<doc>(?:(?!-/).)*)-/\s*)?@\[(?P<attributes>[^\]]*\bopen_question\b[^\]]*)\]\s*'
                      r'(?:def|abbrev)\s+(?P<name>[^\s:]+)\s*:\s*Prop\b', re.S)
REGISTRY = "lefttosolve2/open-math-agents"
OMA_UPSTREAM = f"https://github.com/{REGISTRY}.git"
OMA_SPARSE_PATHS = (
    "/data/extra.json",
    "/data/status_overrides.json",
    "/data/sources/curated.json",
    "/data/sources/stackexchange.json",
)
PALOMAR_HOST = "data.palomar-registry.org"
PALOMAR_RESULTS_PATH = "/api/v1/results"
PALOMAR = f"https://{PALOMAR_HOST}{PALOMAR_RESULTS_PATH}?q=frontier-map-count-only"
STATUS_PRIORITY = {"solved": 3, "claimed": 2}
MIRROR = re.compile(r"\bmirror of\b|\bcopy of\b|\bextracted from\b|\bpreserved exactly\b|\bas released on\b"
                    r"|[’']s claimed proof\b", re.I)
SOFTWARE = re.compile(r"\bcompiler\b|\bCPython\b|\bgenerate .* code\b|\btranslate \w+ functions\b"
                      r"|\b(?:programming|small) language\b", re.I)
MENTION_FIELDS = ("key", "where", "title", "date", "link", "venue", "checked_at")
COVERAGE_FIELDS = ("key", "venue", "status", "checked_at")
EXTERNAL_TARGET_FIELDS = ("id", "collection", "title", "area", "url", "oma_override", "source_registry")
COLLECTION_FIELDS = ("collection", "registry", "formalized", "open_count", "claimed_or_solved", "unflagged_open", "link")
DEFAULT_STACKEXCHANGE_LIMIT = 100
COLLECTION_LINKS = {
    "google-deepmind/formal-conjectures": UPSTREAM,
    "Erdős Problems (not formalized)": "https://www.erdosproblems.com",
    "Open Problem Garden": "https://www.openproblemgarden.org",
    "Wikipedia list (not formalized)": "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics",
    "MathOverflow (top open)": "https://mathoverflow.net/questions/tagged/open-problems",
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
    found = []
    for text in sources.values():
        for match in QUESTION.finditer(text):
            name = match["name"]
            spaces = re.findall(r"^namespace\s+(\S+)", text[:match.start()], re.M)
            statement = re.sub(r"\s+", " ", (match["doc"] or "").strip().split("\n\n")[0]).replace("`", "")
            settled = re.search(rf"^\s*theorem\s+\S+\s*:\s*(¬\s*)?{re.escape(name)}\s*:=", everything, re.M)
            status = "Open" if not settled else "Refuted" if settled[1] else "Proved"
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


def oma_status_overrides(
    open_records,
    entries=None,
    oma_cache=None,
    proof_names=None,
    palomar_entries=None,
    palomar_cache=None,
):
    """Match open declarations against OMA status_overrides.json, OMA merged proofs/*.lean, and Palomar Registry."""
    live_mode = entries is None
    if entries is None:
        entries = load_oma_status_overrides(oma_cache=oma_cache)
    if proof_names is None:
        if live_mode or oma_cache is not None:
            proof_names = load_oma_proof_names(oma_cache=oma_cache)
        else:
            proof_names = ()
    if palomar_entries is None:
        if live_mode:
            palomar_entries = load_palomar_results(palomar_cache=palomar_cache)
        else:
            palomar_entries = ()

    normalized_proofs = {_normalize_decl(p) for p in proof_names if _normalize_decl(p)}
    palomar_theorems = _palomar_theorem_set(palomar_entries)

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

        if norm_decl in normalized_proofs or norm_decl in palomar_theorems:
            status_out = _prefer_status(status_out, "solved")

        if status_out != "solved" and haystacks:
            stem = Path(r["path"]).stem
            source = r["source"]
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


def extract_external_targets(
    extra_data,
    curated_data,
    stackexchange_data,
    override_entries=(),
    proof_names=(),
    stackexchange_limit=DEFAULT_STACKEXCHANGE_LIMIT,
):
    """Normalize non-Formal-Conjectures open problems from lefttosolve2/open-math-agents."""
    override_by_id = {
        str(entry["id"]).strip().lower(): str(entry["status"]).strip()
        for entry in override_entries
        if isinstance(entry, dict) and entry.get("id") and entry.get("status")
    }
    normalized_proofs = {_normalize_decl(name) for name in proof_names if name}
    rows_by_id = {}

    def record(pid, collection, title, area, url):
        pid = _clean_text(pid)
        if not pid or pid in rows_by_id:
            return
        status = override_by_id.get(pid.lower(), "")
        if _normalize_decl(pid) in normalized_proofs:
            status = _prefer_status(status, "solved")
        rows_by_id[pid] = {
            "id": pid,
            "collection": _clean_text(collection) or "Other",
            "title": _clean_text(title) or pid,
            "area": _clean_text(area),
            "url": _clean_text(url),
            "oma_override": status,
            "source_registry": REGISTRY,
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

    return sorted(rows_by_id.values(), key=lambda row: (row["collection"], row["id"]))


def summarize_collections(fc_open_now, fc_flagged, external_rows):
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
    for name, items in by_collection.items():
        flagged = sum(1 for item in items if item.get("oma_override") in ("claimed", "solved"))
        ext_summaries.append(
            {
                "collection": name,
                "registry": REGISTRY,
                "formalized": "No",
                "open_count": len(items),
                "claimed_or_solved": flagged,
                "unflagged_open": len(items) - flagged,
                "link": COLLECTION_LINKS.get(name, f"https://github.com/{REGISTRY}"),
            }
        )
    ext_summaries.sort(key=lambda row: (-row["open_count"], row["collection"]))
    return rows + ext_summaries


def build_external_collections(
    out,
    oma_cache,
    fc_open_now,
    fc_flagged,
    stackexchange_limit=DEFAULT_STACKEXCHANGE_LIMIT,
    sync=True,
):
    """Sync OMA data files, write external-targets.csv and collections.csv, and return figures and totals."""
    if sync:
        sync_oma_cache(oma_cache)
    data_dir = Path(oma_cache) / "data"
    extra_data = json.loads((data_dir / "extra.json").read_text(encoding="utf-8"))
    curated_data = json.loads((data_dir / "sources" / "curated.json").read_text(encoding="utf-8"))
    stackexchange_data = json.loads((data_dir / "sources" / "stackexchange.json").read_text(encoding="utf-8"))
    override_entries = load_oma_status_overrides(oma_cache=oma_cache)
    proof_names = load_oma_proof_names(oma_cache=oma_cache)

    external_rows = extract_external_targets(
        extra_data,
        curated_data,
        stackexchange_data,
        override_entries=override_entries,
        proof_names=proof_names,
        stackexchange_limit=stackexchange_limit,
    )
    collection_rows = summarize_collections(fc_open_now, fc_flagged, external_rows)

    with (out / "external-targets.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, EXTERNAL_TARGET_FIELDS, lineterminator="\n")
        w.writeheader()
        w.writerows(external_rows)

    with (out / "collections.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, COLLECTION_FIELDS, lineterminator="\n")
        w.writeheader()
        w.writerows(collection_rows)

    ext_collections = [row for row in collection_rows if row["formalized"] == "No"]
    ext_unflagged = sum(int(row["unflagged_open"]) for row in ext_collections)
    figures = [
        ["external_collections", REGISTRY, len(ext_collections), ""],
        ["external_targets", REGISTRY, len(external_rows), ""],
        ["external_unflagged", REGISTRY, ext_unflagged, ""],
    ]
    totals = {
        "external_targets": len(external_rows),
        "external_unflagged": ext_unflagged,
    }
    return figures, totals


SEARCH_PAUSE = 7  # seconds between keys: GitHub allows ten code searches a minute
RATE_LIMIT_WAIT = 65  # seconds before a search that GitHub refused for its rate limit is tried again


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
        if attempt < 2 and any("rate-limited" in (venue.error or "") for venue in report.venues):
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


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--days", type=int, default=30, help="Length of the window in days.")
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache" / "truth-mines" / "formal-conjectures")
    parser.add_argument("--oma-cache", type=Path, default=None,
                        help="Cache directory for the sparse checkout of lefttosolve2/open-math-agents.")
    parser.add_argument("--out", type=Path, default=Path(__file__).parent / "data")
    parser.add_argument("--pull-requests", action="store_true", help="Count recent pull requests by area with gh.")
    parser.add_argument("--repositories", type=int, default=0, metavar="N",
                        help="List the N most starred Lean repositories created in the window with gh.")
    parser.add_argument("--targets", action="store_true",
                        help="List every open statement with the open pull requests aimed at its file.")
    parser.add_argument("--external-targets", action="store_true",
                        help="Track non-Formal-Conjectures open-problem collections from lefttosolve2/open-math-agents.")
    parser.add_argument("--stackexchange-limit", type=int, default=DEFAULT_STACKEXCHANGE_LIMIT, metavar="N",
                        help="Maximum number of top unaccepted MathOverflow questions to include in external-targets.csv.")
    search = parser.add_mutually_exclusive_group()
    search.add_argument("--mentions", action="store_true",
                        help="Search public venues for the search keys of this library's questions.")
    search.add_argument("--mentions-only", action="store_true",
                        help="Refresh outside links and search coverage without rebuilding the other layers.")
    parser.add_argument("--sources", action="store_true",
                        help="Ask GitHub and the Palomar registry how much the two registries hold.")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.mentions_only:
        if args.pull_requests or args.repositories or args.targets or args.external_targets or args.sources:
            parser.error("--mentions-only cannot refresh the other layers")
        figures = [[row["measure"], row["source"], row["value"], row["since"]]
                   for row in read_csv(args.out / "sources.csv") if not row["measure"].startswith("own_")]
        totals = {row["metric"]: int(row["value"]) for row in read_csv(args.out / "totals.csv")}
        summary = {}
    else:
        figures, totals, summary = build_collection(args)

    links, question_figures = build_questions(args.out, refresh=args.mentions or args.mentions_only)
    with (args.out / "sources.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["measure", "source", "value", "since"])
        w.writerows(figures + question_figures)
    totals.update(check_missed_cases(args.out, links))
    with (args.out / "totals.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["metric", "value"])
        w.writerows(totals.items())
    print(json.dumps({**summary, "totals": totals}))


def build_collection(args):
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
    if args.external_targets or args.targets:
        sync_oma_cache(oma_cache)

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
            palomar_cache=palomar_cache,
        )
        fc_flagged = sum(1 for status in oma_map.values() if status in ("claimed", "solved"))
        with open(args.out / "targets.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["declaration", "area", "path", "new", "open_pull_requests", "open_issues", "oma_override"])
            for r in open_now:
                decl = r["declaration"]
                w.writerow([decl, r["source"], r["path"], "No" if decl in then else "Yes",
                            aimed[r["path"]], issues_map.get(decl, 0), oma_map.get(decl, "")])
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
            sync=False,
        )
        figures += ext_figures
        totals.update(ext_totals)

    with (args.out / "snapshot.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["snapshot", "date", "commit"])
        w.writerow(["then", old_date[:10], old])
        w.writerow(["now", new_date.isoformat()[:10], new])
    return figures, totals, {"then": old, "now": new, "days": args.days}


def build_questions(out, refresh):
    library = questions()
    mention_path = out / "mentions.csv"
    coverage_path = out / "mention-coverage.csv"
    outside, coverage = read_csv(mention_path), read_csv(coverage_path)
    if refresh:
        keys = list(dict.fromkeys(key for question in library for key in question["keys"]))
        outside, coverage = mentions(keys, outside)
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
    shown = {"flips": {r["declaration"] for r in read_csv(out / "flips.csv")},
             "repositories": {r["name"] for r in read_csv(out / "repositories.csv") if r["kind"] == "other"}}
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
            elif case["key"] in shown[case["layer"]]:
                caught += 1
                w.writerow([case["event"], case["date"], "Yes", case["key"]])
            else:
                w.writerow([case["event"], case["date"], "No", "Not in the data"])
    return {"cases_shown": caught, "cases_total": len(cases)}


if __name__ == "__main__":
    main()
