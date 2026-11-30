"""Build the outside frontier map: two snapshots of the upstream problem collection and their difference.

Usage, from the repository root:

    python3 frontier-map/build.py --days 30

The script keeps a clone of the upstream repository in --cache, indexes every tagged statement
at the newest commit and at the last commit before the window, and writes four files to --out:
totals.csv, areas.csv, flips.csv, and snapshot.csv. With --pull-requests it also counts, for
each area, the pull requests opened in the window whose title names the area. With
--repositories N it lists the N Lean repositories created in the window that have the most
stars, which is where large results outside the collection first appear. Both need `gh`. With
--mentions it searches public venues for the `search_keys` of this library's open questions and
lists who mentions them. A venue that fails stops the build, so that the list is never partial.
With --targets it reads every open pull request of the collection with the files it touches, and
writes targets.csv: each open statement with the number of open pull requests aimed at its file.

missed-cases.csv lists events that this project once failed to notice. The builder checks which
of them the map now shows and writes the answer to recall.csv.
"""
import argparse
import collections
import csv
import datetime
import json
import re
import subprocess
import sys
from pathlib import Path

UPSTREAM = "https://github.com/google-deepmind/formal-conjectures"
OPEN, SOLVED = "research open", "research solved"
ROOT = Path(__file__).resolve().parents[1]
SEARCH_KEYS = re.compile(r'@\[[^\]]*\bsearch_keys((?:\s+"[^"]*")+)\s*\]\s*(?:def|abbrev)\s')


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
        rows.append([item["full_name"], item["created_at"][:10], item["stargazers_count"], text[:140]])
    return rows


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
    keys = []
    for path in sorted((ROOT / "TruthMines").rglob("*.lean")):
        for group in SEARCH_KEYS.findall(path.read_text(encoding="utf-8")):
            keys.extend(re.findall(r'"([^"]*)"', group))
    return list(dict.fromkeys(keys))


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
    free_by_area = {}
    if args.targets:
        aimed = aimed_pull_requests()
        open_now = sorted((r for r in now.values() if r["category"] == OPEN), key=lambda r: (r["source"], r["declaration"]))
        with open(args.out / "targets.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["declaration", "area", "path", "new", "open_pull_requests"])
            for r in open_now:
                w.writerow([r["declaration"], r["source"], r["path"], "No" if r["declaration"] in then else "Yes",
                            aimed[r["path"]]])
        free_by_area = collections.Counter(r["source"] for r in open_now if not aimed[r["path"]])
        totals["open_free"] = sum(free_by_area.values())
        totals["new_open_free"] = sum(1 for r in open_now if not aimed[r["path"]] and r["declaration"] not in then)

    areas = sorted({a for a, _ in count_now} | {a for a, _ in count_then})
    flipped_by_area = collections.Counter(r["source"] for r in flips)
    with open(args.out / "areas.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["area", "open_then", "open_now", "solved_then", "solved_now", "flipped", "pull_requests", "free"])
        for a in areas:
            prs = pull_requests(a, since.date().isoformat()) if args.pull_requests else ""
            w.writerow([a, count_then[(a, OPEN)], count_now[(a, OPEN)], count_then[(a, SOLVED)], count_now[(a, SOLVED)],
                        flipped_by_area[a], prs, free_by_area.get(a, 0) if args.targets else ""])

    with open(args.out / "flips.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["declaration", "area", "proof", "link"])
        for r in flips:
            link = r.get("formal_proof") or ""
            w.writerow([r["declaration"], r["source"], proof_host(link), link])

    repositories = new_repositories(since.date().isoformat(), args.repositories) if args.repositories else []
    if args.repositories:
        with open(args.out / "repositories.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["name", "created", "stars", "description"])
            w.writerows(repositories)

    if found is not None:
        with open(args.out / "mentions.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["key", "where", "title", "date", "link"])
            w.writerows(found)
    links = []
    if (args.out / "mentions.csv").exists():
        with open(args.out / "mentions.csv", newline="", encoding="utf-8") as f:
            links = [row["link"] for row in csv.DictReader(f)]

    shown = {"flips": {r["declaration"] for r in flips}, "repositories": {r[0] for r in repositories}}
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
