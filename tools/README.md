# Verification and problem-indexing tools

These standalone Python scripts use only the Python standard library (Python 3.11 or later for `verify_certificates.py`).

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
python3 tools/verify_lean.py --compiled --jobs 4 --json TruthMines/KuperbergQuadrilateral/*.lean
```

Files with no non-private theorems (such as helper or definition-only modules) pass by default; pass `--require-theorems` to require at least one non-private theorem or lemma.

To verify on a disposable remote compute host without storing repository state there, sync the checkout to a temporary directory on that host and run `python3 tools/verify_lean.py` remotely.

## Verify declarative proof certificates

`verify_certificates.py` audits `certificates/<family>/manifest.toml` manifests (stdlib-only, Python 3.11+). Every family directory under `certificates/` must carry a `manifest.toml` declaring:

- `schema_version = 1`, `family`, and a non-empty `[[claims]]` list.
- For each claim: `id`, `summary`, `tier` (`standard` or `heavy`), optional `lean_reduction` links to `TruthMines.*` modules, pinned `inputs` (`path` + `sha256`, or immutable `zenodo_doi` + `filename` + `sha256` for rare >50–100 MiB artifacts), optional isolated `[[claims.build]]` steps writing to `{build_dir}`, and non-empty `[[claims.checks]]` containing at least one `positive` check and at least one `negative` (tampered/refuted-input) check.

The runner fails closed on missing manifests, stray top-level files, unknown keys, path traversal, SHA-256 mismatches, non-Zenodo external inputs, broken `lean_reduction` references, non-zero positive checks, zero-exit negative checks, missing required stdout/stderr substrings, and timeouts. Under `--tier standard`, `heavy` claims still undergo schema and input SHA-256 checks and are reported explicitly as `deferred_heavy` rather than silently passed; pass `--require-all-tiers` or `--tier all` to require execution of every tier.

```sh
python3 -E -B tools/verify_certificates.py --all --tier standard
python3 -E -B tools/verify_certificates.py --diff origin/main --tier standard --json
python3 -E -B tools/verify_certificates.py certificates/krzyz-eighth-exact --tier all
```

## Index open problems from Formal Conjectures

`index_formal_conjectures.py` scans a local checkout of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and writes deterministic JSONL records for tagged statements, including `source_repo` and `source_commit` provenance detected from git (or overridden via `--source-repo` and `--source-commit`). When the target directory is a git checkout, it reads files directly from the `HEAD` commit tree by default so `source_commit` always matches the indexed text; pass `--working-tree` to index uncommitted files on disk (which omits `source_commit` when `FormalConjectures/` is dirty).

To screen out conjectures that already have open upstream proofs or discussions before starting work, pass `--check-github` (uses GitHub GraphQL with exact PR changed-file matching when `GH_TOKEN` or `GITHUB_TOKEN` is set, falling back to REST otherwise), `--save-github-activity` / `--github-activity-json` to cache or reuse the snapshot offline, and `--only-untouched` to keep only statements with zero matching upstream PRs and issues.

```sh
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --summary
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --ams 11 --questions-only
python3 tools/index_formal_conjectures.py --root /path/to/formal-conjectures --check-github --save-github-activity /tmp/fc_activity.json --only-untouched --summary
```

## Check external prior art before investing effort

`check_prior_art.py` queries public external surfaces across fifteen venues:

- `upstream_prs_issues` for upstream PRs, issues, and external links posted in their comments (default `google-deepmind/formal-conjectures`).
- `github_issues`, `github_repositories` (sorted by `updated`, with unquoted token fallback when a quoted phrase returns zero hits), and `github_code` for GitHub-wide issues, repositories (names, descriptions, and README files), and code.
- `palomar` for the Palomar Registry API (5-minute cache TTL).
- `lefttosolve` for the live [lefttosolve.com](https://lefttosolve.com/) APIs (`/api/problems?q=`, `/api/problems/<decl>`, and `/api/solved-elsewhere`, 2–15 minute cache TTL).
- `erdosproblems` for [teorth/erdosproblems](https://github.com/teorth/erdosproblems) `data/problems.yaml` when Erdős `#N` or OEIS `Axxxxxx` identifiers are queried (15-minute cache TTL with ETag `304` revalidation; `not_applicable` otherwise).
- `arxiv` for arXiv preprints, with DataCite `10.48550` fallback on HTTP 403 or 429 (6-hour cache TTL).
- `openalex` for published literature (7-day cache TTL, unquoted sanitized search with `per-page=25`, free DOI lookup plus citing-works check, and `Authorization: Bearer` authentication).
- `hexagon` for Hexagon Math preprints (`hexagonmath.org/api/v1/works`, 2-hour cache TTL).
- `airr` for [airr.science](https://airr.science/) AI-assisted mathematics, physics, and quantum preprints (`airr.science/assets/search-index.json`, 15-minute cache TTL with gzip and ETag `304` revalidation; disable with `--skip-airr`).
- `zenodo` for Zenodo records, with DataCite `10.5281` fallback on HTTP 403 or 429 (6-hour cache TTL).
- `isitsolved` for the [isitsolved.com](https://isitsolved.com/) search API (15-minute cache TTL).
- `qiqcop` for the [QIQCOP Zoo](https://qiqc-op.com/) live JSON index (`qiqc-op.com/api/index.json`) tracking solved quantum-information and error-correction problems (15-minute cache TTL with ETag `304` revalidation; disable with `--skip-qiqcop`).
- `live_miners` for watched fast-moving AI-science and Lean repositories (`WATCHED_MINER_REPOS`, indexed format-agnostically with GitHub `#L<lineno>` links via authenticated GitHub Contents API with ETag `304` revalidation when a token is available; 30-minute cache TTL, reporting `partial` only when at least half of watched indexes fail).

Pass `--live` for fast real-time checks (keeping 1-term `openalex`, 1-term `arxiv`, `airr`, `qiqcop`, `live_miners`, and the live registries while skipping `zenodo`, with a 25-second wall-clock budget), `--terms-from FILE` to extract terms from a PR body (last standalone `<!-- prior-art-terms: {...} -->` comment merged with unambiguous IDs outside `## Prior-art check` up to 6 terms, falling back to the first non-generic `#`/`##` heading), `--exclude-url URL` to hide the PR under review, `--exclude-source-repo OWNER/REPO` to exclude a repo's code/repo/Zenodo hits while keeping sibling PRs in `github_issues`, and `--json` or `--markdown` for formatted output. GitHub code search requires a token from `GH_TOKEN`, `GITHUB_TOKEN`, or `gh auth token`; without a token, `github_code` reports `skipped` and the command exits with code 2 unless `--allow-incomplete` is set.

```sh
python3 tools/check_prior_art.py \
  --decl OeisA251758.conjecture \
  --constant 35336848261 \
  --query A251758 \
  --markdown
```

OpenAlex gives a client without a key about 100 searches a day, shared by everything that runs
from the same address. When that budget is used up the `openalex` venue reports `error` and backs
off until the reported reset window. Set `OPENALEX_API_KEY` in the environment of the command to
authenticate via `Authorization: Bearer`; a free key allows about 1,000 searches a day. The key is
never written to the URL, report, or usage telemetry log (`openalex-usage.jsonl`).

## Run the pre-merge submission gate

`check_submission.py` audits explicit file or directory targets, a git diff (`--diff BASE`, including untracked files), or both. It runs four checks:

- Privacy scan across text files up to 2 MiB for personal home directory paths, private key headers, standard token prefixes, inline credential assignments, and raw non-documentation IPv4 addresses in SSH or URL contexts. Pass `--extra-deny-file PATH` or set `CHECK_SUBMISSION_DENY_PATTERNS` to enforce operator-local regex rules at runtime.
- AST check for bare `assert` statements in non-test Python files under `certificates/`, because `python3 -E -B -O` skips bare assertions.
- Unsound LRAT checker scan blocking `drat-trim` `lrat-check` / `c VERIFIED` in `certificates/` and `papers/` scripts.
- Static Lean hygiene check on in-scope `.lean` files outside `tools/`, blocking raw suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`) and comment-stripped broad imports, bare `sorry`, `native_decide`, and local `axiom` declarations.

To execute declarative certificate verifiers under `certificates/`, use `tools/verify_certificates.py` (installing pinned third-party packages from `tools/verifier-requirements.txt` when required).

The command exits with code 0 when every check passes, code 1 when any check reports an error, and code 2 when arguments are invalid or no targets resolve. Pass `--json` for machine-readable output.

```sh
python3 -E -B tools/check_submission.py certificates/krzyz-eighth-exact
python3 -E -B tools/check_submission.py --diff main
python3 -E -B tools/check_submission.py --diff main --json --extra-deny-file local-deny.txt
```

## Select the Lean files that CI builds and verifies

`lean_targets.py` reads `git diff BASE HEAD` and selects the Lean files that the `Lean 4 verification` CI job builds with `lake build` and audits with `verify_lean.py --compiled`:

- Changed files: the Lean files that the diff adds, copies, modifies, or renames, except `lakefile.lean` and files under `tools/`.
- Downstream files: every other `TruthMines/**/*.lean` module that imports a changed module, or a module that the diff deletes or renames away, directly or through other modules. A change that breaks a shared module's interface therefore fails CI in the modules that use it. Downstream files are audited as well as built, because the macros, elaborators, and tactics of a changed module run inside the modules that import it.

The tool groups the build into one `lake build` per top-level package, with changed packages first. When a diff spans multiple build groups with high uncached build weight, `lean_targets.py` plans up to `--max-shards` (default `8`) parallel CI shards via weighted bin-packing (`--github-output` emits `dag_mode`, `has_foundation`, `shard_count`, and `shards`), and each shard selects its disjoint subset with `--shard-index I --shard-count N`.

When a single heavy package (or heavy downstream package) bottlenecks 1-stage sharding and its import DAG exposes enough independent parallel width, `lean_targets.py` automatically enables **3-stage DAG mode** (`dag_mode=true`):

1. `lean-foundation` (`--stage foundation`, skipped when empty): builds shared base modules once and uploads a run-local bundle via `lean_cache.py export-bundle`.
2. `lean-verify` (`--stage shard --shard-index I --shard-count N`): imports the foundation bundle (`lean_cache.py import-bundle`), checks freshness fail-fast with `lake build --no-build`, builds up to 8 parallel component shards in isolation, and uploads each shard's bundle.
3. `lean-join` (`--stage join`): imports all foundation and shard bundles (deleting each archive immediately after extraction), certifies freshness fail-fast with `lake build --no-build`, builds the remaining fan-in aggregator/downstream modules, and runs the single final `verify_lean.py --compiled --require-compiled` audit over all changed and downstream files under the `MemoryMax=13G` cgroup guard.

Normal small and medium PRs, linear chains, and balanced multi-package diffs remain on the 1-stage path with zero artifact handoff overhead. `lean_targets.py` also lists the Mathlib cache modules that the selected files need, exits with code 1 when a selected file imports a local module that has no file, and selects `TruthMines/Core/NumberTheory/ModPow.lean` alone as a smoke target when only Lean configuration changes (`--lean-config-changed`).

```sh
python3 tools/lean_targets.py --base origin/main
python3 tools/lean_targets.py --base origin/main --plan-out /tmp/lean_targets.json
python3 tools/lean_targets.py --base origin/main --shard-index 0 --shard-count 4
python3 tools/lean_targets.py --base origin/main --stage join --shard-count 8 --plan-out /tmp/join.json
```

### Shared Lean build cache

On a push to `main`, CI checks for a snapshot of local modules eligible for caching: cross-package shared modules (imported across top-level `TruthMines/` packages together with their transitive local dependencies) plus non-`decide +kernel` internal dependencies of heavy packages (`>= 50` non-shared internal modules) that import a shared module. Package-internal `decide +kernel` modules and their intra-package downstream importers are excluded from `heavy_package_internal_modules` so post-merge `warm-lean` runs stay bounded while cross-package shared modules remain cached. After static checks and successful or skipped Lean verification, a separate job seeds a missing snapshot, including on the first tooling-only push. It uses the same sequential package builds and warning checks. After 260 minutes of local builds it can checkpoint at a package boundary under a partial key, so the next push can resume within a fresh six-hour job. Failed builds never save.

The key includes a format version, runner OS and architecture, the names and SHA-256 digests of the present `lean-toolchain`, `lakefile.lean`, `lakefile.toml` and `lake-manifest.json`, then a digest of cached source paths and contents. Edits confined to a small unshared package (`< 50` internal modules) need no new snapshot. Only the last digest can vary on fallback. CI bypasses caching if dependency setup changed the configuration. Bump the format version in `lean_cache.py` for incompatible artifact layouts.

PRs, including forks, use only the restore action. GitHub scopes PR writes to the merge ref and lets PRs read the base branch cache. A manual dispatch keeps the cache scope of its original ref even after checking out a PR. Dispatch with a PR number from a non-main branch. The workflow rejects that input on main before fetching PR code. The cache contains public build data only. See [GitHub cache access restrictions](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache).

**Freshness.** Each snapshot carries SHA-256 digests of local sources. Even when the snapshot predates or postdates the diff base, the helper excludes changed, added and removed sources and their transitive importers. Verification also excludes every selected target, including unchanged downstream files. Only eligible upstream bundles are expanded into `.lake/build`. Lake still builds the full selection, and `verify_lean.py --compiled --require-compiled` checks freshness via `lake build --no-build` and audits the compiled modules and trace logs.

In Lake 4.35.0, [Module.recFetchInput and Module.recBuildLean](https://github.com/leanprover/lean4/blob/v4.35.0/src/lean/lake/Lake/Build/Module.lean) read and hash source text, mix Lean, options and import artifact traces into the dependency trace, and require the outputs to exist. [SavedTrace.replayIfUpToDate' and fetchFileHash](https://github.com/leanprover/lean4/blob/v4.35.0/src/lean/lake/Lake/Build/Common.lean) compare the saved dependency hash and can trust output `.hash` sidecars. New checkout mtimes do not invalidate matching traces or rescue missing or mismatched traces in normal mode. Never use `--old` here. Bundles include `.trace`, `.olean`, `.ilean`, generated C and any additional module or bitcode outputs. Omitting C would force rebuilds. Sidecars are excluded so Lake recomputes artifact hashes. No timestamps or traces are synthesized.

**Capacity.** The helper logs measured bundle sizes and counts. It stages whole cross-package shared modules first (then heavy-package internals) in descending direct importer count, capped at 2 GiB of ZIP files and 8 GiB expanded. Mathlib, external packages, toolchains, native objects and setup files stay out. GitHub evicts older entries under its shared 10 GB default quota, including competition from pip caches. There is no guaranteed retention.

After disk reclamation and external dependencies, restoration requires 6 GiB free for the Actions download and staged ZIPs (up to 2 GiB each) plus a 2 GiB reserve. Extraction checks remaining space again, leaves 2 GiB for builds, then removes staging. Saving budgets for another copy during Actions compression. The caps bound cache overhead, not the space or time required by a cold build. A cache miss still runs the same verification.

## Run unit tests

```sh
python3 -m unittest discover -s tools -p 'test_*.py'
```
