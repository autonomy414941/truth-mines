"""Build the outside frontier map from the public places it watches.

Usage, from the repository root:

    python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --mentions --sources

The map watches four places, and every figure it writes belongs to one of them.

1. The problem collection google-deepmind/formal-conjectures. The builder keeps a clone in --cache,
   indexes every tagged statement at the newest commit and at the last commit before the window,
   and writes what changed: snapshot.csv, totals.csv, areas.csv, flips.csv. With --pull-requests it
   counts, for each area, the pull requests opened in the window whose title names the area. With
   --targets it reads every open pull request with the files it touches and writes targets.csv:
   each open statement with the number of open pull requests aimed at its file.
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
import json
import re
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

UPSTREAM = "https://github.com/google-deepmind/formal-conjectures"
OPEN, SOLVED = "research open", "research solved"
ROOT = Path(__file__).resolve().parents[1]
QUESTION = re.compile(r'(?:/--(?P<doc>(?:(?!-/).)*)-/\s*)?@\[(?P<attributes>[^\]]*\bopen_question\b[^\]]*)\]\s*'
                      r'(?:def|abbrev)\s+(?P<name>[^\s:]+)\s*:\s*Prop\b', re.S)
REGISTRY = "lefttosolve2/open-math-agents"
PALOMAR = "https://data.palomar-registry.org/api/v1/results?q=frontier-map-count-only"
MIRROR = re.compile(r"\bmirror of\b|\bcopy of\b|\bextracted from\b|\bpreserved exactly\b|\bas released on\b"
                    r"|[’']s claimed proof\b", re.I)
SOFTWARE = re.compile(r"\bcompiler\b|\bCPython\b|\bgenerate .* code\b|\btranslate \w+ functions\b"
                      r"|\b(?:programming|small) language\b", re.I)
MENTION_FIELDS = ("key", "where", "title", "date", "link", "venue", "checked_at")
COVERAGE_FIELDS = ("key", "venue", "status", "checked_at")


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


def oma_status_overrides(open_records, entries=None):
    """Match open declarations against lefttosolve2/open-math-agents data/status_overrides.json."""
    if entries is None:
        request = urllib.request.Request(
            OMA_OVERRIDES_URL,
            headers={"Accept": "application/json", "User-Agent": "frontier-map-builder"},
        )
        try:
            with urllib.request.urlopen(request, timeout=20) as response:
                entries = json.load(response).get("entries", [])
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
                entries = json.loads(raw).get("entries", [])
            except Exception:
                return {}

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
        for entry in entries
        if isinstance(entry, dict) and entry.get("status")
    ]

    matched = {}
    for r in open_records:
        decl = r["declaration"]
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
                matched[decl] = status
                break
    return matched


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
    parser.add_argument("--out", type=Path, default=Path(__file__).parent / "data")
    parser.add_argument("--pull-requests", action="store_true", help="Count recent pull requests by area with gh.")
    parser.add_argument("--repositories", type=int, default=0, metavar="N",
                        help="List the N most starred Lean repositories created in the window with gh.")
    parser.add_argument("--targets", action="store_true",
                        help="List every open statement with the open pull requests aimed at its file.")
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
        if args.pull_requests or args.repositories or args.targets or args.sources:
            parser.error("--mentions-only cannot refresh the other layers")
        figures = [[row["measure"], row["source"], row["value"], row["since"]]
                   for row in read_csv(args.out / "sources.csv") if not row["measure"].startswith("own_")]
        totals = {row["metric"]: int(row["value"]) for row in read_csv(args.out / "totals.csv")}
        summary = {}
    else:
        figures, totals, summary = build_collection(args)

    links, question_figures = build_questions(args.out, refresh=args.mentions or args.mentions_only)
    with (args.out / "sources.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["measure", "source", "value", "since"])
        w.writerows(figures + question_figures)
    totals.update(check_missed_cases(args.out, links))
    with (args.out / "totals.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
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
    unaimed_by_area = {}
    issues_by_area = {}
    if args.targets:
        aimed = aimed_pull_requests()
        open_now = sorted((r for r in now.values() if r["category"] == OPEN), key=lambda r: (r["source"], r["declaration"]))
        issues_map = aimed_issues(open_now)
        oma_map = oma_status_overrides(open_now)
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
