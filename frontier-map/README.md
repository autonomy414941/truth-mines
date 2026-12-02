# Outside frontier map

The map tracks changes outside this library so work starts on open problems. It watches five public places, and every figure belongs to one of them. No figure is a total for mathematics as a whole.

| Place | What the map reads |
| --- | --- |
| Curated famous open-problem frontiers, exclusions, and 30-field coverage | Hand-curated frontiers (`famous-frontiers.csv`) checked for drift against OpenAlex or Crossref, DataCite or arXiv, Zenodo, HexagonMath, and local mentions or flips. Paired with `excluded-and-claims.csv` and the 30-field coverage table (`data/landscape.csv`). |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Two snapshots, every statement that moved from open to solved between them, open pull requests, and open issues. |
| New Lean repositories on GitHub | The repositories created in the window that have the most stars. |
| External registries and preprint feeds | `lefttosolve2/open-math-agents` (`extra.json`, `extra2.json`, `curated.json`, `stackexchange.json`, `statements.json`, `placeholders.json`, `settled_elsewhere`, `elsewhere_cleared.json`, `status_overrides.json`, merged proofs, and open pull requests), Palomar Registry, `teorth/erdosproblems` (raw GitHub with `gh api` fallback), arXiv OAI-PMH across all 30 non-`math.GM` and non-`math.HO` `math.*` categories (with DataCite `10.48550` fallback), AIM Problem Lists (`http://aimpl.org/`), live MathOverflow `open-problems`, HexagonMath, and Kourovka Notebook edition status (`10.48550/arxiv.1401.0300`). |
| This library's own questions | Where public venues use their search keys. |

The map shows where to look. It does not prove that a question is still open. Check each question for prior work before starting and again before announcing a result.

## Rebuild

Run the builder from the repository root. You need Python 3.10 or later, git, and a signed-in `gh` for commands that query GitHub.

```sh
python3 frontier-map/build.py --days 30 --pull-requests --repositories 40 --targets --external-targets --mentions --drift --sources
```

The builder validates `famous-frontiers.csv` and `excluded-and-claims.csv` and writes these CSV files to `data/`. Commit the result so git history records what changed between builds.

| File | Content |
| --- | --- |
| `sources.csv` | Headline figures for the five places, OMA and HexagonMath summary counts, Kourovka edition metadata, and per-venue health status rows (`venue_health_*` and `venue_status_*`). |
| `snapshot.csv` | Date and commit of the two `formal-conjectures` snapshots. |
| `totals.csv` | Open and solved counts at both snapshots, external target counts, frontier and exclusion counts, and 30-field coverage totals. |
| `areas.csv` | Per-area counts for `formal-conjectures`, with recent pull requests, unaimed counts, and open issues. |
| `flips.csv` | Every `formal-conjectures` statement that moved from open to solved in the window. |
| `targets.csv` | Every open statement of `formal-conjectures`, whether it was added in the window, aimed open pull requests, matching open issues, external status overrides (`solved`, `claimed`, or `placeholder`), and `local_status` from `excluded-and-claims.csv`. |
| `collections.csv` | Side-by-side summary of `formal-conjectures`, materialized external collections, and the `OEIS conjectures (not formalized)` summary row. |
| `external-targets.csv` | Open problems from `extra.json`, curated non-OEIS collections in `extra2.json` (including AI Science Tracker, Literature, Burdzy, Information Theory, Gillibert, MathOverflow, Math.SE, and capped deduplicated arXiv abstracts), `curated.json`, top unaccepted MathOverflow (default 200) and Math.SE (default 100) questions from `stackexchange.json`, live MathOverflow `open-problems`, AIM Problem Lists, HexagonMath recent open problems, and up to 400 recent arXiv open problems round-robined across all 30 `math.*` categories. |
| `famous-frontiers.csv` | Curated inner frontiers enriched with `local_status` and drift-check results (`drift_status`, `drift_hits`, `drift_latest_date`, `drift_latest_title`, `drift_latest_url`, `drift_checked_at`). |
| `excluded-and-claims.csv` | Validated and priority-sorted local registry of active Truth Mines claims, solved traps, crowded swarms, and dead ends. |
| `landscape.csv` | Coverage and blind-spot coordinates across all 30 canonical arXiv `math.*` fields (`math.AC` through `math.ST`), recording counts for Formal Conjectures, external targets, recent arXiv, AIM Problem Lists, HexagonMath works, curated frontiers, drift alerts, Truth Mines questions, and `coverage_tier` (`high`, `medium`, `low`, or `blind_spot`). |
| `repositories.csv` | Most-starred Lean repositories created in the window, tagged `mirror`, `software`, or `other`. |
| `ours.csv` | This library's `@[open_question]` declarations, Lean status, outside link counts, and search coverage. |
| `mentions.csv` | Outside links for this library's search keys, with source venue and check time. |
| `mention-coverage.csv` | Status and timestamp of the latest search attempt for each search key and venue. |
| `recall.csv` | Which events in `missed-cases.csv` the map catches. |

Without `--sources`, registry rows are omitted from `sources.csv`. Without `--external-targets`, external collection rows are omitted from `sources.csv` and `totals.csv`. Without `--mentions`, the builder preserves existing `mentions.csv` and `mention-coverage.csv`. Without `--drift`, the builder preserves valid prior drift results for `data/famous-frontiers.csv`, resets entries whose curated `latest_date` advanced past `drift_latest_date` or `drift_checked_at`, and checks local `mentions.csv` and `flips.csv` signals.

Use partial flags when you want a fast refresh on top of the existing snapshot.

```sh
# Zero-network local refresh of ours.csv, curated frontiers, exclusions, local_status overlays, landscape.csv, and recall.csv
python3 frontier-map/build.py --ours-only

# Refresh local layers plus live 4-venue drift checks on curated frontiers
python3 frontier-map/build.py --ours-only --drift

# Refresh up to 25 search keys (prioritizing unchecked and incomplete keys)
python3 frontier-map/build.py --mentions-only --mentions-limit 25
```

## Staged refresh

`frontier-map/refresh.py` runs `build.py` in a temporary staging directory, validates every required CSV header and schema invariant (including all 30 rows and valid `coverage_tier` values in `landscape.csv`), and atomically replaces only changed files.

```sh
python3 frontier-map/refresh.py --mode full
python3 frontier-map/refresh.py --mode fast
python3 frontier-map/refresh.py --mode ours-only
python3 frontier-map/refresh.py --mode drift-only
python3 frontier-map/refresh.py --mode mentions-only --mentions-limit 25 --dry-run
```

`.github/workflows/refresh-frontier-map.yml` runs `refresh.py` on manual `workflow_dispatch` with optional `mode`, `dry_run`, and `mentions_limit` inputs, runs the `frontier-map` unit tests, and commits changes only when `frontier-map/data/` differs.

## External venues and caching

`frontier-map/venues.py` owns external HTTP access, typed status reporting (`VenueFetchResult` with `ok`, `fallback_ok`, `rate_limited`, or `error`), and local JSON caching under `~/.cache/truth-mines/frontier-map-venues/` (24-hour TTL for drift and API queries, 7-day TTL for AIM Problem Lists).

- **arXiv wide ingestion.** Primary queries use arXiv OAI-PMH (`export.arxiv.org/oai2`, capped at 8 pages) across all 30 non-`math.GM` and non-`math.HO` `math.*` categories. If OAI-PMH fails, ingestion falls back to DataCite (`api.datacite.org/dois?prefix=10.48550`) per category.
- **Drift venues.** Live `--drift` checks four external venues alongside local `mentions.csv` and `flips.csv`: OpenAlex Works API (with automatic Crossref REST API fallback on HTTP 429 or error), DataCite `10.48550` (with arXiv Atom fallback), Zenodo REST API (concept-grouped, rate-limited at 2.5 seconds between live calls, strict phrase matching), and HexagonMath JSON API (matching `arxivId`, `doi`, and embedded comment links).
- **Explicit venue health.** When any live venue fails or recycles cached CSV rows, `sources.csv` records `venue_health_degraded` and per-venue `venue_status_*` rows (including `stale_cache`) instead of hiding the degradation.
- **Erdos problems fallback.** If `raw.githubusercontent.com` returns HTTP 429 or an error for `teorth/erdosproblems`, `venues.py` falls back to `gh api repos/teorth/erdosproblems/contents/data/problems.yaml`.

## Curated frontiers, drift checks, and 30-field coverage

`frontier-map/famous-frontiers.csv` is a hand-curated map of landmark problems across mathematics with each problem's `overall_status`, smallest open case, latest primary result, `latest_date`, `primary_source_url`, `gap_type`, `verification_surface`, and `watch_query`.

Each row carries one of four `overall_status` values:

- `open`: No peer-reviewed or kernel-certified resolution exists for the main problem.
- `partially_settled`: Major cases, asymptotic regimes, or parameter slices are settled while well-defined open cases remain.
- `claimed_under_review`: A full resolution has been announced or formally checked in a preprint/repository and is awaiting independent audit, peer review, or formal waiting periods; live drift stays active so confirmations or refutations surface automatically.
- `settled`: Conclusively resolved (peer-reviewed, independently verified, or kernel-certified with consensus). External drift queries and local flip alerts are skipped deterministically, keeping `drift_status = "current"` and `drift_hits = 0` (`drift_checked_at` updates to the run timestamp on `--drift` and is preserved idempotently on offline `--ours-only` runs).

For `open`, `partially_settled`, and `claimed_under_review` rows:

- Hits count only when dated strictly after `latest_date` and distinct from `primary_source_url` by normalized URL, DOI, or arXiv ID.
- `drift_status` is `drift_detected` when any strictly newer external or local hit appears. It is `current` when every live venue succeeds (`ok` or `fallback_ok`) with zero newer hits. It is `incomplete` when a live venue fails with no newer hit found, preserving prior drift hits. It resets to `not_checked` when curated `latest_date` advances to or past `drift_latest_date`, or strictly past `drift_checked_at`.
- A `current` status reflects only the queried venues. It does not prove that no new result exists elsewhere.

`frontier-map/excluded-and-claims.csv` records problems in four local categories (`solved_trap`, `claimed`, `crowded_swarm`, `dead_end`). Its `id` and semicolon-separated `target_ids` overlay onto `targets.csv`, `external-targets.csv`, and `data/famous-frontiers.csv` as `local_status`, resolving collisions by priority (`solved_trap` > `claimed` > `crowded_swarm` > `dead_end`). A `solved_trap` entry may link to a `famous-frontiers.csv` row whose `overall_status` is `settled`, `claimed_under_review`, or `partially_settled`, keeping worker guardrails aligned with the unified frontier map.

`frontier-map/landscape.py` aggregates all layers onto the 30 canonical arXiv `math.*` categories in `data/landscape.csv`. Each field gets a deterministic `coverage_tier`:

- `high` when `famous_frontiers_curated >= 2` and `external_targets_open >= 20`.
- `medium` when `external_targets_open >= 10` or `famous_frontiers_curated >= 1`.
- `low` when any tracked count is greater than 0.
- `blind_spot` when every tracked count is 0.

## Choosing a target

`targets.csv` lists every open statement in `formal-conjectures` with aimed open pull requests (`open_pull_requests`), matching open issues (`open_issues`), external status (`oma_override`), and local overlay (`local_status`). External overrides read `lefttosolve2/open-math-agents` (`status_overrides.json`, `settled_elsewhere` minus overturned entries in `elsewhere_cleared.json`, merged `proofs/*.lean`, `placeholders.json`, and up to 1,000 most-recently-updated open pull requests), `teorth/erdosproblems`, and the Palomar Registry. Precedence is `solved` > `claimed` > `placeholder`.

A row with zero pull requests, zero issues, empty `oma_override`, and empty `local_status` is still not guaranteed free. Always run `tools/check_prior_art.py` before starting work.

## Our own questions

The builder reads each `@[open_question]` declaration with its docstring and `search_keys` from `TruthMines/**/*.lean`. A question is `Proved` or `Refuted` when a theorem in the sources states it or its negation, and `Open` otherwise.

With `--mentions`, the builder runs `tools/check_prior_art.py` for each key (or up to `--mentions-limit` keys, prioritizing unchecked and incomplete keys first). Rate-limit retry waits (`RATE_LIMIT_WAIT`) trigger only on GitHub rate limits (`github_*` and `upstream_prs_issues`), never on OpenAlex or other external API HTTP 429 responses.

## Events the project once missed

`missed-cases.csv` lists events that this project missed in the past. Each row names the layer and key to check. Add a row whenever the project misses an event, and widen the map until `recall.csv` shows `Yes`.

## What the map leaves out

- Work that appears only in an issue, comment, or registry outside the queried venues.
- Unmerged proofs that use none of our search keys (`tools/index_formal_conjectures.py --check-github` covers upstream pull requests).
- Full unmaterialized tails: the 18,000+ OEIS conjectures in OMA `extra2.json` appear as a summary row in `collections.csv` rather than individual rows in `external-targets.csv`, OMA open pull requests cap at 1,000 most-recently-updated PRs, and `extra2.json` arXiv abstracts cap at 300 round-robined entries.
- New repositories with few stars, renamed declarations, and results beyond five hits per search key and venue.
