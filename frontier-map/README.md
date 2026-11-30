# Outside frontier map

The map shows what changed outside this library, so that work starts where the frontier is. It compares two snapshots of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and lists every statement that moved from open to solved between them. `data/snapshot.csv` names the two commits.

The map shows where to look. It is not proof that a question is still open: check each question for prior work before work starts on it and again before a result is announced.

## Rebuild

Run the builder from the repository root. It needs Python 3.10 or later and git, and a signed-in `gh` for everything that searches GitHub. It takes about three minutes.

```sh
python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --mentions --targets
```

The builder writes these files to `data/`. Commit the result. The history of `data/` then shows what changed between two builds.

| File | Content |
| --- | --- |
| `snapshot.csv` | The date and commit of the two snapshots |
| `totals.csv` | Open and solved statements at both snapshots |
| `areas.csv` | The same counts for each area of the collection, with recent pull requests |
| `flips.csv` | Every statement that moved from open to solved |
| `repositories.csv` | The Lean repositories created in the window that have the most stars |
| `targets.csv` | Every open statement, whether it was added in the window, and the open pull requests aimed at its file |
| `mentions.csv` | What public venues hold for the search keys of this library's open questions |
| `recall.csv` | Which events of `missed-cases.csv` the map shows |

## Choosing a target

`targets.csv` answers which open problems nobody has claimed in the collection. A pull request aims at a file when it touches at most three problem files, so a bulk edit claims nothing. Rows with `open_pull_requests` 0 are free, and rows with `new` `Yes` were added in the window.

Free means unclaimed in the collection and nothing more. The problem can be solved elsewhere, or be hard enough that nobody tries. Run the prior-work search for a problem before work starts on it.

## Mentions of our own questions

An open question carries the terms to search for outside the library: `@[open_question, search_keys "A251758"]`. With `--mentions`, the builder reads the keys from the Lean sources and runs `tools/check_prior_art.py` for each one. A question without keys is not searched, so give every new question the name of its source.

If a venue fails, the builder stops and writes nothing. Run it again, or leave out `--mentions` to keep the last list.

## Events the project once missed

`missed-cases.csv` lists events that this project failed to notice in time. Each row names the part of the map that should show the event and the key to look for. The builder checks every row against the data it has just written. Add a row when the project misses an event again, and widen the map until the row reads `Yes`.

`data/ours.csv` lists the questions of this library with what was found outside it. A person or an agent writes that file after a search for prior work.

`page.html` is the source of the page that displays the data files. This command writes a preview of the page that opens in any browser. The preview shows the content and not the final styles.

```sh
python3 frontier-map/preview.py > map-preview.html
```

## What the map leaves out

- A proof that waits in an unmerged pull request for a statement that none of our questions names. `tools/index_formal_conjectures.py --check-github` covers those.
- A statement that was renamed. It counts as removed and added.
- More than five results for one search key and venue.
- Results announced only in a paper or a post.

The pull request counts come from a search of titles, and a pull request that only mentions an area is counted too.
