# Outside frontier map

The map shows what changed outside this library, so that work starts where the frontier is. It watches four public places, and every figure it writes belongs to one of them. No figure is a total for mathematics as a whole.

| Place | What the map reads |
| --- | --- |
| The collection [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Two snapshots, and every statement that moved from open to solved between them |
| New Lean repositories on GitHub | The repositories created in the window that have the most stars |
| The registries lefttosolve2/open-math-agents and Palomar | How much each holds |
| This library's own questions | Where public venues use their search keys |

The map shows where to look. It is not proof that a question is still open: check each question for prior work before work starts on it and again before a result is announced.

## Rebuild

Run the builder from the repository root. It needs Python 3.10 or later and git, and a signed-in `gh` for everything that searches GitHub. It takes about three minutes.

```sh
python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --mentions --sources
```

The builder writes these files to `data/`. Commit the result. The history of `data/` then shows what changed between two builds.

| File | Content |
| --- | --- |
| `sources.csv` | The headline figures of the four places, one measure in each row |
| `snapshot.csv` | The date and commit of the two snapshots of the collection |
| `totals.csv` | Open and solved statements of the collection at both snapshots |
| `areas.csv` | The same counts for each area of the collection, with recent pull requests |
| `flips.csv` | Every statement of the collection that moved from open to solved |
| `targets.csv` | Every open statement of the collection, whether it was added in the window, open pull requests aimed at its file, matching open issues, and any `lefttosolve2/open-math-agents` status override |
| `repositories.csv` | The Lean repositories created in the window that have the most stars, each marked `mirror`, `software`, or `other` |
| `ours.csv` | The library's questions, their Lean status, the number of outside links, and search coverage |
| `mentions.csv` | Outside links for the library's search keys, with the source and the time the search found each link |
| `mention-coverage.csv` | The status and time of the latest attempt for each search key and source |
| `recall.csv` | Which events of `missed-cases.csv` the map shows |

Without `--sources` the registry rows are missing from `sources.csv`. Without `--mentions` the builder keeps both the outside links and their search coverage from the last run.

To refresh the outside links, search coverage, and missed-case report using the existing collection snapshot, run:

```sh
python3 frontier-map/build.py --mentions-only
```

## Choosing a target

`targets.csv` gives, for each open statement of the collection, the number of open pull requests aimed at its file (`open_pull_requests`), the number of open upstream issues that reference its file or problem ID (`open_issues`), and any matching status in `lefttosolve2/open-math-agents` `data/status_overrides.json` (`oma_override`). A pull request aims at a file when it touches at most three problem files, so a bulk edit does not count.

A row with `open_pull_requests` 0, `open_issues` 0, and an empty `oma_override` is still not guaranteed to be a free problem: active work can appear in closed pull request comments, in unindexed registry entries, or in external repositories and papers. Use these columns to filter out obvious collisions first, and always run `tools/check_prior_art.py` (which also inspects comments on matched upstream PRs/issues and queries OpenAlex alongside arXiv) before work starts.

Rows with `new` `Yes` were added in the window.

## New repositories

`repositories.csv` keeps every repository that the search returns. The builder marks a row `mirror` when its description says that it is a copy of another repository, and `software` when the description names a software project. It marks every other row `other`. The page shows only the rows marked `other`, and the check against `missed-cases.csv` uses only those rows too.

## Our own questions

The builder reads the questions from the Lean sources: each `@[open_question]` declaration with its docstring and its `search_keys`. A question is `Proved` or `Refuted` when a theorem in the sources states it or its negation, and `Open` otherwise. CI compiles those theorems and audits their axioms, so `ours.csv` reports the sources and does not replace that check.

An open question carries the terms to search for outside the library: `@[open_question, search_keys "A251758"]`. With `--mentions`, the builder runs `tools/check_prior_art.py` for each key. A question without keys is not searched, so give every new question the name of its source.

The map labels a question `Incomplete` when some of its searches failed, were skipped, or have yet to run. The search coverage panel lists failed and skipped attempts. The builder keeps earlier links from an unavailable source and updates the links from sources that completed their searches. Run the builder again with `--mentions` to retry.

## Events the project once missed

`missed-cases.csv` lists events that this project failed to notice in time. Each row names the part of the map that should show the event and the key to look for. The builder checks every row against the data it has just written. Add a row when the project misses an event again, and widen the map until the row reads `Yes`.

## The page

`page.html` is the source of the page that displays the data files. This command writes a preview of the page that opens in any browser. The preview shows the content and not the final styles.

```sh
python3 frontier-map/preview.py > map-preview.html
```

## What the map leaves out

- Work on a problem of the collection that shows only in an issue or in a registry.
- A proof that waits in an unmerged pull request and uses none of our search keys. `tools/index_formal_conjectures.py --check-github` covers those.
- The contents of the two registries. The map reads their size and searches them for our keys.
- A new repository with few stars.
- A statement that was renamed. It counts as removed and added.
- More than five results for one search key and venue.
- Results announced only in a paper or a post.

The pull request counts for each area come from a search of titles, and a pull request that only mentions an area is counted too.
