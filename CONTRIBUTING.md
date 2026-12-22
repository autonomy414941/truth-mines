# Contributing to Truth Mines

Read [AGENTS.md](AGENTS.md) for the mission, significance bar, consolidation, and foundation rules, and [REVIEW.md](REVIEW.md) for how pull requests are judged. Detailed CLI options for all repository scripts live in [tools/README.md](tools/README.md).

## Pull request workflow

- **Branch from `main`.** Open pull requests from a feature branch (or a fork branch off `upstream/main`); never push directly to `main`. Check open pull requests and issues first to avoid duplicating active work.
- **Draft vs. Ready PRs.** Before investing heavily in a large formalization or heavy kernel computation, open a **Draft PR** once you have the exact target statement types (using `sorry` or explicit hypotheses for unfinished proofs), a concrete proof strategy, and `check_prior_art.py` output—or when you want early feedback on consolidation or foundation scope and interfaces—to get early feedback on external novelty, statement fidelity, and strategy. Do not open empty or placeholder Draft PRs just to save work; preserving work on a branch requires no PR. Automated Draft feedback runs once per PR, and Drafts do not run full CI builds or merge. Mark a PR **Ready** only after all required checks below pass.
- **Layout and globs.** `lakefile.toml` discovers `TruthMines/` modules automatically via globs. Keep temporary scratch files outside `TruthMines/` and never commit `.lake/` build artifacts.
- **Trust-boundary files.** Fork PRs may not modify Lean configuration files (`lean-toolchain`, `lakefile.toml`, `lakefile.lean`, `lake-manifest.json`), and edits to governance, verification, or workflow files (`AGENTS.md`, `CONTRIBUTING.md`, `REVIEW.md`, `TruthMines/Core/FOUNDATIONS.md`, `tools/`, `.github/`) require maintainer review rather than automated merge.

## External prior-art check

Before investing heavily in an external problem, and again before marking a PR Ready, query public literature and live problem registries:

```sh
python3 -E -B tools/check_prior_art.py --markdown --query "<problem>"
```

Add `--decl` or `--constant` when relevant, or `--live` for a fast real-time pass. Include the generated Markdown block—keeping its `<!-- prior-art-terms: ... -->` comment intact—in the PR body so reviewers can re-check live registries with the same terms.

## Checking a Lean file

`lake lean <file>` checks a single file with the project's Lean options (including `autoImplicit = false`), rebuilding modified imports as needed and reusing up-to-date compiled dependencies. Each invocation elaborates the target file from its first line. It does not check downstream importers or replace the Ready checks below.

## Verification before marking Ready

GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) enforces the following checks on Ready PRs. Run the applicable subset locally against your base branch (`upstream/main` on a fork, or `origin/main`):

1. **Select and build PR-scoped Lean targets** (changed modules plus downstream importers, with zero `sorry` warnings; `lean_targets.py` compares the base commit with `HEAD` and excludes uncommitted edits):
   ```sh
   python3 -E -B tools/lean_targets.py --base upstream/main
   lake build <selected-modules>
   ```
2. **Audit compiled Lean artifacts and axioms** for selected files under `TruthMines/` (helper-only modules pass by default; use narrow `Mathlib.*` imports):
   ```sh
   python3 -E -B tools/verify_lean.py --compiled --require-compiled <files>
   ```
   For changed Lean files outside `TruthMines/`, omit `--require-compiled`.
3. **Verify changed certificate families** (when adding or editing files under `certificates/`):
   ```sh
   python3 -E -B -O tools/verify_certificates.py --diff upstream/main --tier standard
   ```
   When adding or editing `tier = "heavy"` claims, also run `--tier heavy` (or `--tier all`) locally; CI automatically executes changed heavy claims in the dedicated `heavy-certificates` job as a required `CI Gate` check.
4. **Run tool unit tests** (when editing files under `tools/`):
   ```sh
   python3 -B -m unittest discover -s tools -p 'test_*.py' -v
   ```
5. **Run the static submission gate**:
   ```sh
   python3 -E -B -O tools/check_submission.py --diff upstream/main
   ```

## Public repository hygiene

Truth Mines is a public repository. Never commit secrets, credentials, tokens, private hostnames or non-documentation IP addresses, local absolute paths, compiled binaries, or `__pycache__` directories.
