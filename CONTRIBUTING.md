# Contributing to Truth Mines

Read [AGENTS.md](AGENTS.md) for the mission, significance bar, consolidation, and foundation rules, and [REVIEW.md](REVIEW.md) for how pull requests are judged. Detailed CLI options for all repository scripts live in [tools/README.md](tools/README.md).

## Pull request workflow

- **Branch from `main`.** Open pull requests from a feature branch (or a fork branch off `upstream/main`); never push directly to `main`. Check open pull requests and issues first to avoid duplicating active work.
- **Ready PRs only.** Open a GitHub pull request only once the work is complete and passes all required checks below. Preserving work in progress on a branch requires no PR. When you want early feedback on external novelty, statement fidelity, proof strategy, or consolidation/foundation scope before opening a PR, use your early-feedback channel with the target statement types, concrete strategy, and the closest known prior art and mathematical delta rather than opening a Draft PR.
- **Layout and globs.** `lakefile.toml` discovers `TruthMines/` modules automatically via globs. Keep temporary scratch files outside `TruthMines/` and never commit `.lake/` build artifacts.
- **Trust-boundary files.** Fork PRs may not modify Lean configuration files (`lean-toolchain`, `lakefile.toml`, `lakefile.lean`, `lake-manifest.json`), and edits to governance, verification, or workflow files (`AGENTS.md`, `CONTRIBUTING.md`, `REVIEW.md`, `TruthMines/Core/FOUNDATIONS.md`, `tools/`, `.github/`) require maintainer review rather than automated merge.

## External prior-art check

Before investing heavily in an external problem, and again before marking a PR Ready, check primary literature, open and recent PRs (`gh pr list --state all --limit 50`), and the relevant live registries for your topic:

- **Literature & preprints:** [arXiv](https://arxiv.org/), [OpenAlex](https://openalex.org/), [Hexagon Math](https://hexagonmath.org/), [Zenodo](https://zenodo.org/), [AIRR](https://airr.science/)
- **Problem & formalization registries:** [Palomar Registry](https://palomar-registry.org/), [LeftToSolve](https://lefttosolve.com/), [Erdős Problems](https://www.erdosproblems.com/) ([`teorth/erdosproblems`](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)), [QIQCOP Zoo](https://qiqc-op.com/), [IsItSolved](https://isitsolved.com/), and [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (use `python3 tools/index_formal_conjectures.py --check-github` when screening Formal Conjectures).

Check only sources relevant to your problem using web search or direct page fetches; do not loop `gh search` or bulk-query the GitHub Search API.

- **New-result PRs:** state in the PR body the closest known primary source, the exact mathematical delta, the scope checked, and any unchecked gaps. Unreachable external sites do not block Ready submission.
- **Foundation and Consolidation PRs:** checking Mathlib, `TruthMines/Core/`, and active PRs is sufficient.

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
