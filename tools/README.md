# Verification tools

These standalone Python scripts use only the Python standard library (Python 3.11 or later for `verify_certificates.py`).

## Verify a Lean 4 file

`verify_lean.py` invokes `tools/audit_env.lean` inside Lean (`lean --run` or `lake env lean --run`) so imports, declarations, sorry warnings, kernel types, and transitive axioms are read directly from Lean's kernel environment (via `env.constants.map₂` in source mode or loaded `.olean` module data in `--compiled` mode, using a Tarjan-SCC memoized axiom collector across all `ConstantInfo` constructors) rather than scraped by regex or parsed from stdout. It enforces four checks:

- The file compiles with zero errors, zero `sorry` warnings (including unnamed `example` blocks via compiler diagnostics / Lake `.trace` logs), and zero lexical suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`, checked unconditionally across raw source, plus bare `sorry` tokens outside comments and strings). Because unnamed `example` blocks emit no constant into the Lean environment, no theorem can depend on an `example`; lexical directive scanning closes warning-suppression hygiene bypasses on `example` blocks (though dynamically constructed option names inside metaprograms remain outside lexical scanning).
- Every local declaration in the file (`theorem`, `lemma`, `def`, `instance`, `abbrev`, `axiom`, `inductive`, `private` helpers, and macro-generated declarations) depends only on the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). This blocks `sorryAx`, local axioms, and `native_decide` compiler axioms.
- The JSON output includes the kernel-elaborated type (`Lean.Meta.ppExpr`) for each verified theorem, exposing all implicit and explicit binders for audit logs and review. Because definitionally equal Lean types can pretty-print differently, bind evidence acceptance in Lean itself via a named `Prop` declaration and a theorem whose type names it, then audit that theorem with `verify_lean.py --json --theorem`. For files under `TruthMines/Results/<Pkg>/` (`Statement.lean`, `Statement/*.lean`, `Solution.lean`), `verify_lean.py` automatically enforces the specification/solution contract (`Claim.<name>` bijection with exact structural constant and universe parameters, no `opaque`, no unreachable source theorems, no legacy dependencies) and emits `claim_bodies`, `claim_definitions`, and `external_claim_deps`.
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

## Run the pre-merge submission gate

`check_submission.py` audits explicit file or directory targets, a git diff (`--diff BASE`, including untracked files), or both. It runs four checks:

- Privacy scan across text files up to 2 MiB for personal home directory paths, private key headers, standard token prefixes, inline credential assignments, and raw non-documentation IPv4 addresses in SSH or URL contexts. Pass `--extra-deny-file PATH` or set `CHECK_SUBMISSION_DENY_PATTERNS` to enforce operator-local regex rules at runtime.
- AST check for bare `assert` statements in non-test Python files under `certificates/`, because `python3 -E -B -O` skips bare assertions.
- Unsound LRAT checker scan blocking `drat-trim` `lrat-check` / `c VERIFIED` in `certificates/` and `papers/` scripts.
- Static Lean hygiene check on in-scope `.lean` files outside `tools/`, blocking raw suppression directives (`warn.sorry`, `guard_msgs`, `skipKernelTC`), comment-stripped broad imports, bare `sorry`, `native_decide`, local `axiom` declarations, `#print axioms`, `Core/` layout/isolation violations, top-level Lean packages outside `Core/` and `Results/`, and `TruthMines/Results/<Pkg>/` statement/solution layout, import, and `module` header violations.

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

## Concept admission

The normal submission gate checks the graph and landmark schema. The
planner adds both public files for each affected concept. A landmark
edit selects every surviving pair so that deleting a last reference or
moving a question cannot hide a claim. Legacy-only Lean changes retain
their existing selection. The unsharded plan binds the expected concept
paths and indexed names to the base, head and tree. CI reconciles the
versioned fragments with this digest before publishing the audit view.
An empty report can never satisfy a nonempty concept plan.

Run the optional diagnostic probes from the repository root.

```sh
python3 -E -B tools/concept_rehearsal.py -v
python3 -E -B tools/concept_import_probe.py
```

The first command exercises a normalized graph with two concepts and two
legacy modules. It checks ownership, public import flags, file and concept
cycles, gateway pairing, helper reachability and index pointers.
The separate manual workflow runs only these fixtures. It has no PR trigger,
write permissions, shared concurrency group or role in admission.

The second command needs the repository's Lean toolchain installed via
Elan. It creates a temporary library without Mathlib and checks the public
theorem, the absence of the proof from the specification, and the absence
of the helper from the gateway. A direct import of the helper also compiles.
The probe checks both instance search and simplification with the direct
import as a positive control.

For an independent full audit, build every concept gateway first. The
example below assumes the feedback arc set pilot is the only concept.

```sh
lake build TruthMines.Combinatorics.FeedbackArcSets.Theorem
python3 -E -B -O tools/check_concepts.py
```

This example applies to the isolated feedback arc set pilot. The checker
scans the local import graph, checks visibility against a conservative
subset of header syntax and audits every concept file with
`--compiled --require-compiled`. It resolves question and method pointers
against exact declaration names and rejects uncovered claims. It reads
source records offline. A certificate reference is checked for membership
in its manifest. Run the independent certificate controls at the applicable
tiers for any changes to those families.

The reviewer still needs to establish citation accuracy and significance.
