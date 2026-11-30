# Outside frontier map

The map shows what changed outside this library, so that work starts where the frontier is. It compares two snapshots of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and lists every statement that moved from open to solved between them. `data/snapshot.json` names the two commits.

The map shows where to look. It is not proof that a question is still open: check each question for prior work before work starts on it and again before a result is announced.

## Rebuild

Run the builder from the repository root. It needs Python 3.10 or later and git, and `gh` for the pull request counts. It takes about 30 seconds.

```sh
python3 frontier-map/build.py --days 30 --pull-requests
```

The builder writes `data/totals.csv`, `data/areas.csv`, `data/flips.csv`, and `data/snapshot.json`. Commit the result. The history of `data/` then shows what changed between two builds.

`data/ours.csv` lists the questions of this library with what was found outside it. A person or an agent writes that file after a search for prior work.

`page.html` is the source of the page that displays the four data files.

## What the map leaves out

- A proof that waits in an unmerged pull request. `tools/index_formal_conjectures.py --check-github` covers those.
- A statement that was renamed. It counts as removed and added.
- Everything outside this one collection.

The pull request counts come from a search of titles, and a pull request that only mentions an area is counted too.
