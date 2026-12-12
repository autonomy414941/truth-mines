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
- `live_miners` for watched fast-moving AI-math and Lean repositories (`WATCHED_MINER_REPOS`, including `kolinhuang0427/open-math-results`, `kolinhuang0427/open-conjectures`, `LuminaBench/solved-conjectures`, `openai/math`, `jaakkokulhia/game-theory-pack`, `DanielZagaynov/lean-open-problems`, `ObuchiYuki/small-open-problems`, `xennygrimmato/math`, `mxym/math`, `anthropics/formal-math`, `aliuyar1234/verified-math-bounds`, `aliuyar1234/verified-combinatorics`, `gokhanmergen/agentic-information-theory`, `LeeMarshall1113/ai-math-results`, `valenvenk/solved-problems`, `lisresearchgroup/math-rsi`, `1337isnot1337/solved-conjectures`, `Argus-AiTeam/argus-mathematics`, `elder-plinius/V3R1T4S`, `ProgramComputer/open-math-research`, and `Aafimalek/novel-discoveries`; cached 2 hours per index).

Pass `--json` for JSON output or `--markdown` for Markdown output. GitHub code search requires a token from `GH_TOKEN`, `GITHUB_TOKEN`, or `gh auth token`. Without a token, `github_code` reports `skipped` and the command exits with code 2 by default.

```sh
python3 tools/check_prior_art.py \
  --decl OeisA251758.conjecture \
  --constant 35336848261 \
  --query A251758 \
  --markdown
```

OpenAlex gives a client without a key about 100 searches a day, shared by everything that runs
from the same address. When that budget is used up the `openalex` venue reports `error`. Set
`OPENALEX_API_KEY` in the environment of the command to use a key;
a free key allows about 1,000 searches a day. The key is never written to the report.

## Run the pre-merge submission gate

`check_submission.py` audits explicit file or directory targets, a git diff (`--diff BASE`, including untracked files), or both. It runs six checks:

- Privacy scan across text files up to 2 MiB for personal home directory paths, private key headers, standard token prefixes, inline credential assignments, and raw non-documentation IPv4 addresses in SSH or URL contexts. Pass `--extra-deny-file PATH` or set `CHECK_SUBMISSION_DENY_PATTERNS` to enforce operator-local regex rules at runtime.
- AST check for bare `assert` statements in non-test Python files under `experiments/`, because `python3 -E -B -O` skips bare assertions.
- `search_keys` coverage on Lean `@[open_question]` declarations.
- Static Lean hygiene check on in-scope `.lean` files outside `tools/`, blocking raw suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`) and comment-stripped broad imports, bare `sorry`, `native_decide`, and local `axiom` declarations.
- Optional execution of discovered experiment verifiers (`verify*.py`, `independent*.py`, `check*.py`, excluding test files) under `python3 -E -B -O` when you pass `--run-verifiers`. Control the per-script limit with `--verifier-timeout SEC`.
- Automatic `frontier/` verification (`audit_curated.py --strict` and `test_evidence.py`) whenever a target touches `frontier/` or you pass `--check-frontier`. Pass `--skip-frontier` to disable it.

The command exits with code 0 when every check passes, code 1 when any check reports an error, and code 2 when arguments are invalid or no targets resolve. Pass `--json` for machine-readable output.

```sh
python3 -E -B tools/check_submission.py experiments/robbins-rank-stopping
python3 -E -B tools/check_submission.py --diff main --run-verifiers
python3 -E -B tools/check_submission.py --diff main --json --extra-deny-file local-deny.txt
```

## Select the Lean files that CI builds and verifies

`lean_targets.py` reads `git diff BASE HEAD` and selects the Lean files that the `Lean 4 verification` CI job builds with `lake build` and audits with `verify_lean.py --compiled`:

- Changed files: the Lean files that the diff adds, copies, modifies, or renames, except `lakefile.lean` and files under `tools/`.
- Downstream files: every other `TruthMines/**/*.lean` module that imports a changed module, or a module that the diff deletes or renames away, directly or through other modules. A change that breaks a shared module's interface therefore fails CI in the modules that use it. Downstream files are audited as well as built, because the macros, elaborators, and tactics of a changed module run inside the modules that import it.

The tool groups the build into one `lake build` per top-level package, with changed packages first. It also lists the Mathlib cache modules that the selected files need. It exits with code 1 when a selected file imports a local module that has no file, such as a deleted or renamed module. When the diff changes only Lean configuration, pass `--lean-config-changed` to select `TruthMines/Frontier.lean` alone as a smoke target. A diff that changes a module that nothing imports selects no downstream files.

CI does not cache `TruthMines` build outputs, so the job also builds every local module that the selected files import. A change to a module that almost every topic imports, such as `TruthMines/Frontier.lean`, therefore builds most of the repository and can exceed the job's time limit.

```sh
python3 tools/lean_targets.py --base origin/main
python3 tools/lean_targets.py --base origin/main --plan-out /tmp/lean_targets.json
```

## Run unit tests

```sh
python3 -m unittest discover -s tools -p 'test_*.py'
```

## Open-question records

`check_records.py` fails when any Lean proposition under `TruthMines/` marked `@[open_question]` omits `search_keys`. Every `@[open_question]` declaration carries `search_keys` so frontier tools can index and search for it externally.

## Clean weekly release audit and publication

`weekly_release.py` audits a pinned `main` commit in a clean, cache-free temporary checkout and publishes a dated GitHub Release (`vYYYY.MM.DD`) only when every check passes:

- `audit` checks out `--sha` cleanly (no `.lake/build` reuse), runs Python unit tests (`tools/` and `frontier/`), `tools/check_records.py`, `frontier/audit_curated.py --strict`, `lake exe cache get`, full sequential per-package `lake build` (failing on any `sorry` warning), `python3 -B -m frontier --lean`, and `tools/verify_lean.py --compiled` across every tracked `.lean` file outside `lakefile.lean` and `tools/`, writing a SHA-stamped JSON audit report.
- `publish` validates that the JSON report passed, matches the exact `commit_sha` and complete tracked `.lean` file set of a commit in `main`, checks tag/new-commit guards, creates and pushes an annotated tag at that exact SHA, and runs `gh release create --verify-tag` attaching `verify_report.json` (pass `--dry-run` to preview release notes and guards without tagging or publishing).

Splitting `audit` and `publish` allows a credential-less build server to run Lean compilation and return `verify_report.json` while a separate host with GitHub credentials validates the report and publishes the release.

```sh
python3 -B tools/weekly_release.py audit --sha "$(git rev-parse main)" --report-out /tmp/verify_report.json
python3 -B tools/weekly_release.py publish --report /tmp/verify_report.json --dry-run
```
