# Outside frontier map

The map shows what changed outside this library, so that work starts where the frontier is. It watches five public places, and every figure it writes belongs to one of them. No figure is a total for mathematics as a whole.

| Place | What the map reads |
| --- | --- |
| Curated famous open-problem frontiers and local exclusions | Hand-curated inner frontiers (`famous-frontiers.csv`) checked for drift against OpenAlex, arXiv, and local mentions/flips, paired with a local registry of active claims, solved traps, crowded swarms, and dead ends (`excluded-and-claims.csv`) |
| The collection [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Two snapshots, and every statement that moved from open to solved between them |
| New Lean repositories on GitHub | The repositories created in the window that have the most stars |
| The registries lefttosolve2/open-math-agents, Palomar, and teorth/erdosproblems, plus arXiv | How much each registry holds, non-Formal-Conjectures open-problem collections indexed in lefttosolve2/open-math-agents (including settled-elsewhere lists and active open pull requests), live problem status from `teorth/erdosproblems`, and recent arXiv open-problem papers (`math.CO`, `math.GR`, `math.NT`, `math.MG`, `math.AC`, `math.RA`, `math.GT`) |
| This library's own questions | Where public venues use their search keys |

The map shows where to look. It is not proof that a question is still open: check each question for prior work before work starts on it and again before a result is announced.

## Rebuild

Run the builder from the repository root. It needs Python 3.10 or later and git, and a signed-in `gh` for everything that searches GitHub. It takes about three minutes.

```sh
python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --external-targets --mentions --drift --sources
```

The builder validates `famous-frontiers.csv` and `excluded-and-claims.csv` and writes these files to `data/`. Commit the result. The history of `data/` then shows what changed between two builds.

| File | Content |
| --- | --- |
| `sources.csv` | The headline figures of the five places, one measure in each row |
| `snapshot.csv` | The date and commit of the two snapshots of the collection |
| `totals.csv` | Open and solved statements of the collection at both snapshots, plus external target, frontier, and local exclusion counts |
| `areas.csv` | The same counts for each area of the collection, with recent pull requests |
| `flips.csv` | Every statement of the collection that moved from open to solved |
| `targets.csv` | Every open statement of the collection, whether it was added in the window, open pull requests aimed at its file, matching open issues, any external status override from `lefttosolve2/open-math-agents` (`data/status_overrides.json`, `data/settled_elsewhere`, merged `proofs/*.lean`, and recent open pull requests), `teorth/erdosproblems` (`data/problems.yaml`), or the Palomar Registry (`theorem_names`), and any overlaid `local_status` from `excluded-and-claims.csv` |
| `collections.csv` | Side-by-side summary of `google-deepmind/formal-conjectures` and each unformalized open-problem collection tracked from `lefttosolve2/open-math-agents` and arXiv |
| `external-targets.csv` | Non-Formal-Conjectures open problems from `lefttosolve2/open-math-agents` (`data/extra.json`, `data/sources/curated.json`, and top unaccepted MathOverflow questions from `data/sources/stackexchange.json`) plus `arXiv recent open problems` (`math.CO`, `math.GR`, `math.NT`, `math.MG`, `math.AC`, `math.RA`, `math.GT`), tagged by collection, matched against upstream overrides/registries, and overlaid with `local_status` |
| `famous-frontiers.csv` | Curated flagship inner frontiers enriched with `local_status` and drift-check results (`drift_status`, `drift_hits`, `drift_latest_date`, `drift_latest_title`, `drift_latest_url`, `drift_checked_at`) |
| `excluded-and-claims.csv` | Validated and priority-sorted local registry of active Truth Mines claims, solved traps, crowded swarms, and tried dead ends |
| `repositories.csv` | The Lean repositories created in the window that have the most stars, each marked `mirror`, `software`, or `other` |
| `ours.csv` | The library's questions, their Lean status, the number of outside links, and search coverage |
| `mentions.csv` | Outside links for the library's search keys, with the source and the time the search found each link |
| `mention-coverage.csv` | The status and time of the latest attempt for each search key and source |
| `recall.csv` | Which events of `missed-cases.csv` the map shows |

Without `--sources` the registry rows are missing from `sources.csv`. Without `--external-targets` the external collection rows are omitted from `sources.csv` and `totals.csv`. Without `--mentions` the builder keeps both the outside links and their search coverage from the last run. Without `--drift` the builder preserves previous drift results for `data/famous-frontiers.csv` (resetting stale entries whose curated `latest_date` has advanced, and still checking local `mentions.csv` and `flips.csv` signals).

For lightweight partial refreshes using the existing collection snapshot:

```sh
# Zero-network local refresh of ours.csv, curated frontiers, exclusions, local_status overlays, and recall.csv
python3 frontier-map/build.py --ours-only

# Refresh local layers plus live OpenAlex/arXiv drift checks on curated frontiers
python3 frontier-map/build.py --ours-only --drift

# Refresh outside links, search coverage, local frontiers, and missed-case report
python3 frontier-map/build.py --mentions-only
```

## Automated refresh

`frontier-map/refresh.py` wraps `build.py` in an idempotent staged update: it seeds a temporary staging directory from the existing CSVs, builds into staging, validates headers and totals, and atomically replaces only files whose contents changed.

```sh
python3 frontier-map/refresh.py --mode full
python3 frontier-map/refresh.py --mode fast
python3 frontier-map/refresh.py --mode ours-only
python3 frontier-map/refresh.py --mode drift-only
python3 frontier-map/refresh.py --mode mentions-only --dry-run
```

`.github/workflows/refresh-frontier-map.yml` runs `refresh.py` automatically once a day at 06:15 UTC (and on manual `workflow_dispatch` with `full`, `fast`, `mentions-only`, `ours-only`, or `drift-only`), verifies the unit tests, and commits updated CSVs to `main` only when `frontier-map/data/` changes.

## Curated frontiers, drift checks, and local exclusions

`frontier-map/famous-frontiers.csv` is a hand-curated partial sample of well-known open problems, recording each problem's concrete smallest open case, latest primary result, `latest_date`, `primary_source_url`, `gap_type`, `verification_surface`, and `watch_query`. It is not a census of mathematics.

When `--drift` (or `--mode full` / `--mode drift-only`) runs, `frontiers.py` queries the OpenAlex Works API (using `OPENALEX_API_KEY` from the environment if set) and the arXiv Atom API (respecting a 3.1-second pause between requests), alongside local `mentions.csv` and `flips.csv` signals:

- Hits are counted only when dated strictly after `latest_date` and distinct from `primary_source_url` (by normalized URL, DOI, or arXiv ID), avoiding self-hit false positives.
- `drift_status` is set to `drift_detected` if any strictly newer external or local hit is found, `current` only when every live venue succeeds with zero newer hits, `incomplete` if any live venue fails with no newer hit found (preserving prior drift hits instead of falsely reporting `current`), and `not_checked` when no live check has run yet or when a curated `latest_date` advances past a prior drift hit.
- A `current` status reflects only the indexed venues queried; it does not prove that no new result exists elsewhere.

`frontier-map/excluded-and-claims.csv` records problems in four local categories (`solved_trap`, `claimed`, `crowded_swarm`, `dead_end`). Its `id` and semicolon-separated `target_ids` are overlaid onto `targets.csv`, `external-targets.csv`, and `data/famous-frontiers.csv` as the `local_status` column, resolving collisions by priority (`solved_trap` > `claimed` > `crowded_swarm` > `dead_end`).

## Choosing a target

`targets.csv` gives, for each open statement of the collection, the number of open pull requests aimed at its file (`open_pull_requests`), the number of open upstream issues that reference its file or problem ID (`open_issues`), any matching external status (`oma_override`) from `lefttosolve2/open-math-agents` (`data/status_overrides.json`, `data/settled_elsewhere`, merged `proofs/*.lean`, and up to 1,000 most-recently-updated open pull requests marked `claimed`), `teorth/erdosproblems` (`data/problems.yaml`, matching main `Erdos<N>.erdos_<N>` declarations), or the Palomar Registry (`formalization.theorem_names`), and any local overlay (`local_status`) from `excluded-and-claims.csv`. A pull request aims at a file when it touches at most three problem files, so a bulk edit does not count. `solved` always takes precedence over `claimed`.

A row with `open_pull_requests` 0, `open_issues` 0, an empty `oma_override`, and an empty `local_status` is still not guaranteed to be a free problem: active work can appear in closed pull request comments, in unindexed registry entries, or in external repositories and papers. Use these columns to filter out obvious collisions first, and always run `tools/check_prior_art.py` (which also inspects comments on matched upstream PRs/issues and queries OpenAlex alongside arXiv) before work starts.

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
- The full long tail of the two registries (tens of thousands of StackExchange/OEIS entries and older open PRs beyond the 1,000 most-recently-updated PR window on `lefttosolve2/open-math-agents`). The map indexes `extra.json`, `curated.json`, top unaccepted MathOverflow questions, and recent arXiv open-problem preprints across `math.CO`, `math.GR`, `math.NT`, `math.MG`, `math.AC`, `math.RA`, and `math.GT` (capped at 160 entries over 45 days), and searches both registries for our keys.
- A new repository with few stars.
- A statement that was renamed. It counts as removed and added.
- More than five results for one search key and venue.
- Results announced only in a paper or a post.

The pull request counts for each area come from a search of titles, and a pull request that only mentions an area is counted too.
