# Outside frontier map

The map shows what changed outside this library, so that work starts where the frontier is. It compares two snapshots of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and lists every statement that moved from open to solved between them. `data/snapshot.csv` names the two commits.

The map shows where to look. It is not proof that a question is still open: check each question for prior work before work starts on it and again before a result is announced.

## Rebuild

Run the builder from the repository root. It needs Python 3.10 or later and git, and `gh` for the pull request counts. It takes about 30 seconds.

```sh
python3 frontier-map/build.py --days 30 --pull-requests --repositories 40
```

The builder writes these files to `data/`. Commit the result. The history of `data/` then shows what changed between two builds.

| File | Content |
| --- | --- |
| `snapshot.csv` | The date and commit of the two snapshots |
| `totals.csv` | Open and solved statements at both snapshots |
| `areas.csv` | The same counts for each area of the collection, with recent pull requests |
| `flips.csv` | Every statement that moved from open to solved |
| `repositories.csv` | The Lean repositories created in the window that have the most stars |
| `recall.csv` | Which events of `missed-cases.csv` the map shows |

## Events the project once missed

`missed-cases.csv` lists events that this project failed to notice in time. Each row names the part of the map that should show the event and the key to look for. The builder checks every row against the data it has just written. Add a row when the project misses an event again, and widen the map until the row reads `Yes`.

`data/ours.csv` lists the questions of this library with what was found outside it. A person or an agent writes that file after a search for prior work.

`page.html` is the source of the page that displays the data files. This command writes a preview of the page that opens in any browser. The preview shows the content and not the final styles.

```sh
python3 frontier-map/preview.py > map-preview.html
```

## What the map leaves out

- A proof that waits in an unmerged pull request. `tools/index_formal_conjectures.py --check-github` covers those.
- A statement that was renamed. It counts as removed and added.
- A repository that answers one of our questions without many stars. A search for the name of the question's source finds those.
- Results announced only in a paper or a post.

The pull request counts come from a search of titles, and a pull request that only mentions an area is counted too.
