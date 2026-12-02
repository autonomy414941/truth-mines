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

`check_prior_art.py` searches upstream PRs, issues, and external links posted in their comments (default `google-deepmind/formal-conjectures`), GitHub-wide repositories, issues and code, the Palomar Registry API, `lefttosolve2/open-math-agents` (`proofs/<decl>.lean` and `data/status_overrides.json`), arXiv, and OpenAlex (published non-arXiv literature). It outputs JSON (`--json`) or Markdown (`--markdown`). Repository search matches names, descriptions, and README files of public repositories, including repositories with no issues. GitHub code search needs a token from `GH_TOKEN`, `GITHUB_TOKEN`, or `gh auth token`. Without a token it is marked `skipped`, and the check exits with code 2 by default.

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
