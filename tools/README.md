# Verification and problem-indexing tools

These standalone Python scripts require only Python 3.10 or later.

## Verify a Lean 4 file

`verify_lean.py` invokes `tools/audit_env.lean` inside Lean (`lean --run` or `lake env lean --run`) so imports, declarations, sorry warnings, kernel types, and transitive axioms are read directly from Lean's kernel environment (via `env.constants.map₂` in source mode or loaded `.olean` module data in `--compiled` mode, using a Tarjan-SCC memoized axiom collector across all `ConstantInfo` constructors) rather than scraped by regex or parsed from stdout. It enforces four checks:

- The file compiles with zero errors, zero `sorry` warnings (including unnamed `example` blocks via compiler diagnostics / Lake `.trace` logs), and zero lexical suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`, checked unconditionally across raw source, plus bare `sorry` tokens outside comments and strings). Because unnamed `example` blocks emit no constant into the Lean environment, no theorem can depend on an `example`; lexical directive scanning closes warning-suppression hygiene bypasses on `example` blocks (though dynamically constructed option names inside metaprograms remain outside lexical scanning).
- Every local declaration in the file (`theorem`, `lemma`, `def`, `instance`, `abbrev`, `axiom`, `inductive`, `private` helpers, and macro-generated declarations) depends only on the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). This blocks `sorryAx`, local axioms, and `native_decide` compiler axioms.
- The JSON output includes the kernel-elaborated type (`Lean.Meta.ppExpr`) for each verified theorem, exposing all implicit and explicit binders for audit logs and review. Because definitionally equal Lean types can pretty-print differently, bind evidence acceptance in Lean itself via a named `Prop` declaration and a theorem whose type names it, then audit that theorem with `verify_lean.py --json --theorem`.
- The file header does not import `Mathlib` or `FormalConjecturesUtil`, unless you pass `--allow-broad-mathlib`. Narrow `Mathlib.*` imports reduce per-process memory use during verification.

When a `lakefile.toml` or `lakefile.lean` exists in a parent directory, `verify_lean.py` runs `lake env lean`. Otherwise it runs `lean` directly.

Pass `--compiled` after `lake build` to verify freshness with `lake build --no-build` and audit up-to-date `.olean` modules and `.trace` logs in a single Lean batch process (`mode: "lake-compiled"`). Any stale, unbuilt, synthetic-trace, or non-Lake file automatically falls back to source elaboration. Pass `--jobs N` to run source-mode verifications concurrently.

```sh
python3 tools/verify_lean.py TruthMines/MultiplicativeComplexity/Basic.lean
python3 tools/verify_lean.py --json --theorem TruthMines.MultiplicativeComplexity.separates_Qmap TruthMines/MultiplicativeComplexity/Basic.lean
python3 tools/verify_lean.py --compiled --jobs 4 --allow-no-theorems --json TruthMines/KuperbergQuadrilateral/*.lean
```

To verify on a disposable remote compute host without storing repository state there, sync the checkout to a temporary directory on that host and run `python3 tools/verify_lean.py` remotely.

## Index open problems from Formal Conjectures

`index_formal_conjectures.py` scans a local checkout of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and writes deterministic JSONL records for tagged statements, including `source_repo` and `source_commit` provenance detected from git (or overridden via `--source-repo` and `--source-commit`). When the target directory is a git checkout, it reads files directly from the `HEAD` commit tree by default so `source_commit` always matches the indexed text; pass `--working-tree` to index uncommitted files on disk (which omits `source_commit` when `FormalConjectures/` is dirty).

To screen out conjectures that already have open upstream proofs or discussions before starting work, pass `--check-github` (uses GitHub GraphQL with exact PR changed-file matching when `GH_TOKEN` or `GITHUB_TOKEN` is set, falling back to REST otherwise), `--save-github-activity` / `--github-activity-json` to cache or reuse the snapshot offline, and `--only-untouched` to keep only statements with zero matching upstream PRs and issues.

```sh
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --summary
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --ams 11 --questions-only
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --check-github --save-github-activity /tmp/fc_activity.json --only-untouched --summary
```

## Check external prior art before investing effort

`check_prior_art.py` queries ten public external surfaces across twelve venues:

- `upstream_prs_issues` for upstream PRs, issues, and external links posted in their comments (default `google-deepmind/formal-conjectures`).
- `github_issues`, `github_repositories`, and `github_code` for GitHub-wide issues, repositories (names, descriptions, and README files), and code.
- `palomar` for the Palomar Registry API.
- `lefttosolve` for `lefttosolve2/open-math-agents` (`proofs/<decl>.lean` and `data/status_overrides.json`).
- `arxiv` for arXiv preprints, with DataCite `10.48550` fallback on HTTP 403 or 429.
- `openalex` for published non-arXiv mathematics literature.
- `hexagon` for Hexagon Math preprints (`hexagonmath.org/api/v1/works`).
- `zenodo` for Zenodo records, with DataCite `10.5281` fallback on HTTP 403 or 429.
- `isitsolved` for the [isitsolved.com](https://isitsolved.com/) search API (2-hour cache TTL).
- `live_miners` for watched fast-moving AI-math and Lean repositories (`kolinhuang0427/open-math-results`, `kolinhuang0427/open-conjectures`, `LuminaBench/solved-conjectures`, `openai/math`, `jaakkokulhia/game-theory-pack`; cached 2 hours per index).

Pass `--json` for JSON output or `--markdown` for Markdown output. GitHub code search requires a token from `GH_TOKEN`, `GITHUB_TOKEN`, or `gh auth token`. Without a token, `github_code` reports `skipped` and the command exits with code 2 by default.

```sh
python3 tools/check_prior_art.py \
  --decl OeisA251758.conjecture \
  --constant 35336848261 \
  --query A251758 \
  --markdown
```

OpenAlex gives a client without a key about 100 searches a day, shared by everything that runs
from the same address. When that budget is used up the `openalex` venue reports `error`, and the
record does not pass CI. Set `OPENALEX_API_KEY` in the environment of the command to use a key;
a free key allows about 1,000 searches a day. The key is never written to the report.

## Run the pre-merge submission gate

`check_submission.py` audits explicit file or directory targets, a git diff (`--diff BASE`, including untracked files), or both. It runs seven checks:

- Privacy scan across text files up to 2 MiB for personal home directory paths, private key headers, standard token prefixes, inline credential assignments, and raw non-documentation IPv4 addresses in SSH or URL contexts. Pass `--extra-deny-file PATH` or set `CHECK_SUBMISSION_DENY_PATTERNS` to enforce operator-local regex rules at runtime.
- AST check for bare `assert` statements in non-test Python files under `experiments/`, because `python3 -E -B -O` skips bare assertions.
- Prior-work record completeness for every touched `experiments/<slug>` directory and `search_keys` coverage on Lean `@[open_question]` declarations. The gate requires all venues of `check_prior_art.py` by default. Pass `--allow-legacy-venues` to accept older reports that predate newer venues.
- Static Lean hygiene check on in-scope `.lean` files outside `tools/`, blocking raw suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`) and comment-stripped broad imports, bare `sorry`, `native_decide`, and local `axiom` declarations.
- Blind specification audit verification for any committed `spec-audit.json` or `audit-verdict.json`, checking schema consistency, `status == "PASS"`, and zero SHA-256 drift against the referenced repository-relative Lean file (warning when translator and referee share a vendor).
- Optional execution of discovered experiment verifiers (`verify*.py`, `independent*.py`, `check*.py`, excluding test files) under `python3 -E -B -O` when you pass `--run-verifiers`. Control the per-script limit with `--verifier-timeout SEC`.
- Automatic `frontier-map/` verification (`audit_curated.py --strict` and `test_evidence.py`) whenever a target touches `frontier-map/` or you pass `--check-frontier-map`. Pass `--skip-frontier-map` to disable it.

The command exits with code 0 when every check passes, code 1 when any check reports an error, and code 2 when arguments are invalid or no targets resolve. Pass `--json` for machine-readable output.

```sh
python3 -E -B tools/check_submission.py experiments/robbins-rank-stopping --allow-legacy-venues
python3 -E -B tools/check_submission.py --diff main --run-verifiers
python3 -E -B tools/check_submission.py --diff main --json --extra-deny-file local-deny.txt
```

## Run blind portfolio evaluation

`blind_eval.py` inspects the repository live across `experiments/`, `TruthMines/`, `papers/`, and optional `frontier-map/curated.csv` metadata. It links companion paths automatically and reuses `check_records.py` and `check_submission.py` to compute each result's verification profile.

- `inventory` prints a deterministic Markdown table or JSON report (`--format json`) with summary counts for Lean formalization, manuscripts, assert-free Python verifiers, and complete prior-work records.
- `packet` builds a neutral evaluation packet with a scoring rubric and expected JSON scorecard schema. Blind mode (`--blind`, on by default) removes `catalog_tier` and `catalog_status` and shuffles item order with `--seed N`. Pass `--no-blind` to keep catalog fields in sorted order, `--limit N` to cap item count, and `--only-unformalized` to select results without Lean files.
- `aggregate` validates one or more judge scorecard JSON files and ranks results by Borda points, mean rank, rank spread, mean rubric scores, and modal next action.

```sh
python3 -E -B tools/blind_eval.py inventory
python3 -E -B tools/blind_eval.py packet --blind --seed 42 --limit 10
python3 -E -B tools/blind_eval.py aggregate judge_a.json judge_b.json --format markdown
```

## Audit Lean 4 specifications blindly across vendors

`audit_spec.py` performs a two-pass blind specification alignment check against a verbatim mathematical source statement, catching definition drift, quantifier swaps, boundary truncation, and vacuous hypotheses before external submission:

- **Pass 1 (strictly blind back-translation)**: strips all Lean comments and docstrings (preserving string literals) and asks `--translator` (`claude`, `codex`, or `gemini`) in a fresh empty temporary directory to translate only the Lean specification into plain mathematics without seeing the source statement.
- **Pass 2 (independent alignment referee)**: asks `--referee` (defaulting to a different vendor) in a separate empty temporary directory to compare the Lean specification, Pass 1 back-translation, and verbatim source statement across six required dimensions (`quantifiers`, `domains`, `boundary_cases`, `inequality_direction`, `non_vacuity`, `faithfulness`). Any `fail` item, `unclear` item, or `blocker` issue mechanically rejects `PASS`.
- **`packet`** emits a deterministic offline audit packet (`json` or `markdown`) with raw and comment-stripped SHA-256 digests.
- **`verify`** re-checks a saved verdict JSON against the current Lean file's SHA-256 and consistency rules without calling any model.

```sh
python3 -B tools/audit_spec.py packet TruthMines/EarIntersectingTriangulations/Challenge.lean --format json
python3 -B tools/audit_spec.py run Challenge.lean --source-file statement.txt --translator claude --referee gemini --write-json spec-audit.json
python3 -B tools/audit_spec.py verify spec-audit.json --lean Challenge.lean --format markdown
```

## Search reusable Lean libraries and verifiers

`search_arsenal.py` indexes `TruthMines/**/*.lean` (module exports and public declarations), `experiments/**/{verify,independent,check}*.py` (excluding `test_*.py`), and optional external `PaperLib/` checkouts (`--paperlib PATH`). Any Lean file flagged with `@[megatheorem]`, `@[megatheorem_corollary]`, raw `axiom`, bare `sorry`, or `native_decide` is marked `axiom_clean=False` and excluded by default unless `--include-axiomatic` is passed.

- **`search`** performs deterministic multi-term camelCase/snake_case search with filters (`--kind`, `--tag`, `--package`, `--source`, `--include-private`, `--limit`, `--format text|markdown|json`).
- **`catalog`** summarizes reusable modules, theorems, definitions, verifiers, and technique tags per package (`--format markdown|json`).
- **`tags`** lists counts across all 16 inferred technique tags (`decide-kernel`, `nullstellensatz`, `convex-hull`, `interval-arithmetic`, `sdp-flag-algebra`, `oriented-matroid`, `p-adic`, `graph-theory`, `game-strategy`, `spectral`, `exact-rational`, `polynomial`, `number-theory`, `geometry`, `probability`, `combinatorics`).

```sh
python3 -B tools/search_arsenal.py tags
python3 -B tools/search_arsenal.py search nullstellensatz --limit 10
python3 -B tools/search_arsenal.py search --tag convex-hull --kind lean-decl --format markdown
python3 -B tools/search_arsenal.py catalog --format markdown
```

## Run unit tests

```sh
python3 -m unittest discover -s tools -p 'test_*.py'
```

## Prior-work records

`check_records.py` fails CI when the repository holds work without a record of the search for prior work.

- Every directory under `experiments/` holds `prior-work.md`, the unedited Markdown report of `check_prior_art.py`. Run the search before the work starts, with the name of the source among the queries:

  ```sh
  python3 tools/check_prior_art.py --query '<name of the source>' --markdown > experiments/<name>/prior-work.md
  ```

  The check rejects a report in which a venue failed, and a report made with `--limit` below the default. A list cut at three results once hid a published example that the default list shows.
- Every Lean proposition marked `@[open_question]` carries `search_keys`.

The record shows that a search ran and what it returned. It does not show that someone read the results, and no hits never proves novelty. Search again before a result is announced.
