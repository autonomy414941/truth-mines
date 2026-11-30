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
   mentions.csv. A venue that fails stops the build, so that the list is never partial.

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


def search_keys():
    return list(dict.fromkeys(key for question in questions() for key in question["keys"]))


def mentions(keys):
    sys.path.insert(0, str(ROOT))
    from tools.check_prior_art import run_prior_art_check

    origin = re.sub(r"^.*github\.com[:/]|\.git$", "", git(ROOT, "remote", "get-url", "origin"))
    rows, failed = [], []
    for key in keys:
        report = run_prior_art_check(queries=[key], excluded_repos=[origin])
        for venue in report.venues:
            if venue.status != "ok":
                failed.append(f"{venue.venue} for {key!r}")
            for hit in venue.hits:
                match = re.match(r"https://github\.com/([^/]+/[^/]+)", hit.url)
                where = match.group(1) if match else venue.venue
                if where.split("/")[-1] == key:
                    continue
                rows.append([key, where, re.sub(r"\s+", " ", hit.title).strip(), hit.date or "", hit.url])
    if failed:
        sys.exit("The search did not finish: " + "; ".join(failed) + ". Run again, or build without --mentions.")
    return sorted(set(map(tuple, rows)))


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
    parser.add_argument("--mentions", action="store_true",
                        help="Search public venues for the search keys of this library's open questions.")
    parser.add_argument("--sources", action="store_true",
                        help="Ask GitHub and the Palomar registry how much the two registries hold.")
    args = parser.parse_args()
    found = mentions(search_keys()) if args.mentions else None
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
    args.out.mkdir(parents=True, exist_ok=True)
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
    if args.targets:
        aimed = aimed_pull_requests()
        open_now = sorted((r for r in now.values() if r["category"] == OPEN), key=lambda r: (r["source"], r["declaration"]))
        with open(args.out / "targets.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["declaration", "area", "path", "new", "open_pull_requests"])
            for r in open_now:
                w.writerow([r["declaration"], r["source"], r["path"], "No" if r["declaration"] in then else "Yes",
                            aimed[r["path"]]])
        unaimed_by_area = collections.Counter(r["source"] for r in open_now if not aimed[r["path"]])
        totals["open_unaimed"] = sum(unaimed_by_area.values())
        totals["new_open_unaimed"] = sum(1 for r in open_now if not aimed[r["path"]] and r["declaration"] not in then)

    areas = sorted({a for a, _ in count_now} | {a for a, _ in count_then})
    flipped_by_area = collections.Counter(r["source"] for r in flips)
    with open(args.out / "areas.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["area", "open_then", "open_now", "solved_then", "solved_now", "flipped", "pull_requests", "unaimed"])
        for a in areas:
            prs = pull_requests(a, since.date().isoformat()) if args.pull_requests else ""
            w.writerow([a, count_then[(a, OPEN)], count_now[(a, OPEN)], count_then[(a, SOLVED)], count_now[(a, SOLVED)],
                        flipped_by_area[a], prs, unaimed_by_area.get(a, 0) if args.targets else ""])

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

    if found is not None:
        with open(args.out / "mentions.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["key", "where", "title", "date", "link"])
            w.writerows(found)
    outside = []
    if (args.out / "mentions.csv").exists():
        with open(args.out / "mentions.csv", newline="", encoding="utf-8") as f:
            outside = list(csv.DictReader(f))
    links = [row["link"] for row in outside]

    library = questions()
    with open(args.out / "ours.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["question", "statement", "in_library", "search_terms", "mentions", "places"])
        for q in library:
            hits = [row for row in outside if row["key"] in q["keys"]]
            w.writerow([q["question"], q["statement"], q["in_library"], "; ".join(q["keys"]), len({row["link"] for row in hits}),
                        "; ".join(sorted({row["where"] for row in hits}))])
    figures += [["own_questions", "Truth Mines", len(library), ""],
                ["own_open", "Truth Mines", sum(q["in_library"] == "Open" for q in library), ""],
                ["own_mentions", "Truth Mines", len(set(links)), ""]]
    with open(args.out / "sources.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["measure", "source", "value", "since"])
        w.writerows(figures)

    shown = {"flips": {r["declaration"] for r in flips},
             "repositories": {r[0] for r in repositories if r[4] == "other"}}
    with open(Path(__file__).parent / "missed-cases.csv", encoding="utf-8") as f:
        cases = list(csv.DictReader(f))
    caught = 0
    with open(args.out / "recall.csv", "w", newline="", encoding="utf-8") as f:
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
    totals.update({"cases_shown": caught, "cases_total": len(cases)})
    with open(args.out / "totals.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["metric", "value"])
        w.writerows(totals.items())

    with open(args.out / "snapshot.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["snapshot", "date", "commit"])
        w.writerow(["then", old_date[:10], old])
        w.writerow(["now", new_date.isoformat()[:10], new])
    print(json.dumps({"then": old, "now": new, "days": args.days, "totals": totals}))


if __name__ == "__main__":
    main()
