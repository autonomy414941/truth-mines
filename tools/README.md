# Verification and problem-indexing tools

These standalone Python scripts require only Python 3.10 or later.

## Verify a Lean 4 file

`verify_lean.py` invokes `tools/audit_env.lean` inside Lean (`lean --run` or `lake env lean --run`) so imports, declarations, sorry warnings, kernel types, and axioms are read directly from Lean's elaborator environment (`env.constants.map₂` and `Lean.collectAxioms`) rather than scraped by regex or parsed from stdout. It enforces four checks:

- The file compiles with zero errors and zero `sorry` warnings (including unnamed `example` blocks).
- Every local declaration in the file (`theorem`, `lemma`, `def`, `instance`, `abbrev`, `axiom`, `private` helpers, and macro-generated declarations) depends only on the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). This blocks `sorryAx`, local axioms, and `native_decide` compiler axioms.
- The JSON output includes the kernel-elaborated type (`Lean.Meta.ppExpr`) for each verified theorem, exposing all implicit and explicit binders for audit logs and review. Because definitionally equal Lean types can pretty-print differently, bind evidence acceptance in Lean itself via a named `Prop` declaration and a theorem whose type names it, then audit that theorem with `verify_lean.py --json --theorem`.
- The file header does not import `Mathlib` or `FormalConjecturesUtil`, unless you pass `--allow-broad-mathlib`. Narrow `Mathlib.*` imports reduce per-process memory use during verification.

When a `lakefile.toml` or `lakefile.lean` exists in a parent directory, `verify_lean.py` runs `lake env lean`. Otherwise it runs `lean` directly.

```sh
python3 tools/verify_lean.py TruthMines/MultiplicativeComplexity/Basic.lean
python3 tools/verify_lean.py --json --theorem TruthMines.MultiplicativeComplexity.separates_Qmap TruthMines/MultiplicativeComplexity/Basic.lean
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

`check_prior_art.py` queries five external surfaces in one command — upstream PRs and issues (default `google-deepmind/formal-conjectures`), GitHub-wide issues/PRs and code search (declaration names, terms, and distinctive constants), the Palomar Registry API, `lefttosolve2/open-math-agents` (`proofs/<decl>.lean` and `data/status_overrides.json`), and arXiv — and emits either JSON (`--json`) or a ready-to-record `## Prior-art check` Markdown report (`--markdown`). Set `GH_TOKEN` or `GITHUB_TOKEN` so GitHub code search runs; otherwise `github_code` is marked `skipped` and the overall status is `incomplete` rather than `none_found`.

```sh
python3 tools/check_prior_art.py \
  --decl OeisA251758.conjecture \
  --constant 35336848261 \
  --query A251758 \
  --markdown
```

## Run unit tests

```sh
python3 -m unittest discover -s tools -p 'test_*.py'
```
