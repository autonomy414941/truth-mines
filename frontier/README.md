# Frontier

`frontier/` is the single home for everything unsolved in Truth Mines: the external open-problem catalog across all 30 arXiv `math.*` subjects, the structured evidence ledger, living research notes and testable hypotheses (`notes/`), worker pre-flight checks, and checked Lean `@[open_question]` inspection.

The catalog and notes show where to look, what is already ruled out, and what hypotheses are worth testing. They do not prove that a problem is still open externally. Run `python3 -B frontier/preflight.py <slug>` and verify external novelty via web and literature search against primary sources (using `python3 -B tools/check_prior_art.py` optionally for registry lookups) before committing substantial effort, and check again before announcing a result.

## Inspecting the frontier

```sh
# List active frontiers and open hypotheses/leads (zero-network, no Lake build required)
python3 -B -m frontier
python3 -B -m frontier --all
python3 -B -m frontier --status hypothesis --json
python3 -B -m frontier --restart

# Zero-network pre-flight check before starting work on a problem or slug
python3 -B frontier/preflight.py alon-jaeger-tarsi
python3 -B frontier/preflight.py beal-conjecture
python3 -B frontier/preflight.py bipartite-strong-self-permanent --json --fail-on-settled

# Inspect checked Lean @[open_question] claims and rank plans (requires `lake build`)
python3 -B -m frontier --lean
python3 -B -m frontier --plan path/to/plan.json
python3 -B -m frontier --prior-art TruthMines.AdjacentDivisors.LeastPreimageEightPrimorialQuotient \
  --query A251758 --decl OeisA251758.conjecture --constant 35336848261
```

Preflight reads local package README summaries and scans Lean sources directly, even before a catalog refresh. Try `python3 -B frontier/preflight.py KrzyzUniformBound` or search by registered claim, theorem name, or search key. The unchecked scan labels a claim open when it finds no settlement. It can miss proofs or mistake a declaration for a proof. JSON includes declaration paths and search keys under `static_questions`. These hints never change checked evidence or the settled exit code.

## Living notes and testable hypotheses (`frontier/notes/`)

Each Markdown file under `frontier/notes/<slug>.md` is one permanent dossier for an open problem or a cross-problem structural hypothesis. Notes never move between lifecycle folders; instead each carries lightweight YAML frontmatter:

```yaml
---
status: hypothesis | active | obstructed | settled
related: [optional-curated-slug-1, optional-curated-slug-2]
summary: Optional one-line summary shown by `python3 -B -m frontier`.
---
```

- **`hypothesis`** — An untested or early structural lead, hunch, or cross-problem angle. Under Mission Command, a hypothesis is **never an order or ticket**: investigate it against the repository's goal of finding truth, deepen it if it bears fruit, or record verified obstructions and pivot if it fails.
- **`active`** — An open frontier with verified partial progress or obstructions alongside live surviving avenues worth attacking.
- **`obstructed`** — An explored frontier whose attempted routes hit verified obstructions or external overlap, kept so future workers do not repeat dead ends.
- **`settled`** — A resolved frontier.

Use `## Verified obstructions` for closed or refuted mechanisms and `## Open hypotheses` (or `## Surviving leads`) for live avenues; `frontier/preflight.py` extracts both and matches notes by filename, title, related slugs, and note text. Companion evidence scripts for an obstruction note live beside it in `frontier/notes/<slug>-evidence/`.

When a concrete change would justify another attempt, optionally add bullets under `## Restart conditions` or `## What would change this`. Name the blocking assumption, theorem, or verifier so a later preflight search can find both the note and matching local work.

```markdown
## Restart conditions
- The exhaustive search ruled out pairs. Try triples once the verifier supports them.
- The impossibility proof assumes symmetry. Revisit only for asymmetric witnesses.
```

`python3 -B -m frontier --restart` scans all statuses. Combine it with `--status obstructed` or `--json` to narrow the list or read `restart_conditions`. An absent section gives an empty list. No check requires it or assumes a condition has been met.

## Layout

| Path | Role |
| --- | --- |
| `notes/` | Living research dossiers, cross-problem hypotheses, and verified obstruction records (`status: hypothesis \| active \| obstructed \| settled`). |
| `curated.csv` | Hand-curated source of truth for landmark, Millennium, frontier, and watched problems (`id`, `title`, `field`, `tier`, `status`, `verification`, `attention`, `boundary`, `evidence`, `evidence_date`, `verified_at`, `source_url`, `watch_query`, `aliases`). |
| `evidence.jsonl` | Scoped results (`proof`, `refutation`, `construction`, `bound`, `obstruction`, `flaw`) and reviewed `implication` edges for curated problem cases. |
| `evidence-sources.json` | Verbatim excerpts from versioned sources for checking quotes in offline builds. |
| `__main__.py`, `notes_index.py`, `lean_frontier.py`, `ranker.py` | Unified `python3 -B -m frontier` CLI: living notes index, Lean `#frontier_json` reader, external mention overlay, and `--plan` investigation ranker. |
| `preflight.py` | Zero-network worker pre-flight check across `curated.csv`, `data/problems.csv`, `evidence.jsonl`, `notes/`, `experiments/`, and `TruthMines/`. |
| `cartographer_queue.py` | Read-only audit queue across the four map responsibilities (truth boundary, negative knowledge, implication graph, editorial consistency). |
| `audit_curated.py` | Strict schema, freshness, drift, and `notes/` frontmatter validation (`--strict`). |
| `refresh.py`, `build.py`, `venues.py`, `atlas.py` | Staged atomic catalog builder, external venue fetchers, and local editorial atlas generator (`atlas.html`, ignored by git). |
| `data/` | Generated unified catalog (`problems.csv`, `landscape.csv`, `mentions.csv`, `meta.json`). |
| `missed-cases.csv` | Regression benchmark of past external events the map must catch. |

## Catalog schema

- `tier`: `millennium` | `landmark` | `frontier` | `watch` (in `curated.csv`), plus `catalog` for non-curated registry entries in `data/problems.csv`.
- `status`: `open` | `bounded` | `claimed` | `settled`.
- `verification`: `lean` | `certificate` | `paper` | `unverified` | `none`.
- `attention`: `quiet` | `active` | `crowded` | `ours` | `dead_end`.
- `drift`: `current` | `moved` | `unchecked`. Settled entries stay `current` with `drift_hits = 0` and skip external drift queries.

## Refresh and verification

Run staged atomic refreshes from the repository root via `refresh.py`:

```sh
# Zero-network refresh of curated frontiers, Truth Mines questions, landscape, meta, and atlas.html
python3 -B frontier/refresh.py --mode ours-only

# Regenerate atlas.html from existing data without network calls
python3 -B frontier/refresh.py --mode atlas-only

# Refresh local layers and check live drift venues
python3 -B frontier/refresh.py --mode drift-only

# Full refresh across Formal Conjectures, OMA, arXiv, AIMPL, MathOverflow, HexagonMath, mentions, and drift
python3 -B frontier/refresh.py --mode full

# Validate in staging without modifying files
python3 -B frontier/refresh.py --mode ours-only --dry-run

# Audit catalog, evidence, notes, and unit tests
python3 -E -B -O frontier/audit_curated.py --strict
python3 -B -m unittest discover -s frontier -p 'test_*.py' -v
```

## Cartographer responsibilities

- **Truth and verification boundary.** Keep `status`, `verification`, `evidence_date`, and `verified_at` aligned with primary sources; audit moved, claimed, unverified, and stale landmark rows.
- **Negative knowledge.** Record verified obstructions and flaws in `frontier/notes/<slug>.md` and promote them into structured `obstruction` or `flaw` records in `evidence.jsonl` with pinned quotes in `evidence-sources.json`.
- **Logical implications.** Maintain reviewed `implication` edges in `evidence.jsonl`.
- **Coverage and editorial consistency.** Keep all 30 canonical arXiv `math.*` fields covered with zero blind spots and keep `attention = ours` rows aligned between `curated.csv` and `evidence.jsonl`.

Run `python3 -B frontier/cartographer_queue.py` to inspect pending editorial items across these four responsibilities. The editorial queue lists local Lean packages with no matching curated ID, alias, or explicit package reference in curation or evidence. Generated catalog rows do not hide these candidates. Use `--responsibility editorial_consistency --limit 0` for the full list. These are discovery hints and have no effect on the strict audit.

## Lean plan format (`--plan`)

Pass `--plan path/to/plan.json` to `python3 -B -m frontier` with an `investigations` list (`name`, `seeks`, positive integer `effort`, optional `requires` list using exact Lean names, prefixing `!` for negation) and an optional `attempted` list. Checked theorems discharge prerequisites automatically; proofs depending on `sorry` leave a question open.

## Limitations

- Work appearing only outside the queried registries is not captured automatically.
- Full unmaterialized tails (such as 18,000+ OEIS conjectures) appear as collection summary records in `data/meta.json` rather than individual rows in `data/problems.csv`.
- A `current` drift status reflects only the queried venues and does not guarantee that no newer preprint exists elsewhere.
