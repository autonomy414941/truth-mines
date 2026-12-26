# Contributing to Truth Mines

Read [AGENTS.md](AGENTS.md) for the mission, significance bar, consolidation, and foundation rules, and [REVIEW.md](REVIEW.md) for how pull requests are judged. Detailed CLI options for all repository scripts live in [tools/README.md](tools/README.md).

## Pull request workflow

- **Branch from `main`.** Open pull requests from a feature branch (or a fork branch off `upstream/main`); never push directly to `main`. Check open pull requests and issues first to avoid duplicating active work.
- **Ready PRs only.** Open a GitHub pull request only once the work is complete and passes all required checks below. Preserving work in progress on a branch requires no PR. When you want early feedback on external novelty, statement fidelity, proof strategy, or consolidation/foundation scope before opening a PR, use your early-feedback channel with the target statement types, concrete strategy, and the closest known prior art and mathematical delta rather than opening a Draft PR.
- **Layout and globs.** `lakefile.toml` discovers `TruthMines/` modules automatically via globs. Keep temporary scratch files outside `TruthMines/` and never commit `.lake/` build artifacts.
- **Trust-boundary files.** Fork PRs may not modify Lean configuration files (`lean-toolchain`, `lakefile.toml`, `lakefile.lean`, `lake-manifest.json`), and edits to governance, verification, or workflow files (`AGENTS.md`, `ARCHITECTURE.md`, `CONTRIBUTING.md`, `REVIEW.md`, `tools/`, `.github/`) require maintainer review rather than automated merge.

## Result package layout (`TruthMines/Results/<Pkg>/`)

Shared classical infrastructure lives under `TruthMines/Core/<Subject>/`. Every **new** result package lives under `TruthMines/Results/<Pkg>/` (existing legacy packages under `TruthMines/<LegacyPkg>/` remain untouched, while creating new top-level packages outside `Core/` and `Results/` is blocked by `tools/check_submission.py`).

Every package under `TruthMines/Results/<Pkg>/` separates its formal specification from its proof:

- **`Statement.lean` (required):** must begin with `module`, use `@[expose] public section` (so `module` proof files can unfold claims), and declare one or more public, transparent, closed claim definitions `def TruthMines.Results.<Pkg>.Claim.<name> : Prop := ...`. It may define problem-specific vocabulary and helper theorems referenced by the claims, with **no line-count cap**, **no `opaque` declarations**, and **no unreachable source-written `theorem`/`lemma` declarations**. Its direct and transitive local imports are restricted to `TruthMines.Core.*`, its own 1-level `TruthMines.Results.<Pkg>.Statement.<Name>` submodules, and other `TruthMines.Results.<OtherPkg>.Statement*` modules (never proof/solution modules or legacy top-level packages).
- **`Statement/<Name>.lean` (optional, max 1 level deep):** vocabulary submodules following the same `module`, import, no-`opaque`, and no-unreachable-theorem rules, transitively imported by `Statement.lean`. All `Claim.*` declarations live in `Statement.lean`.
- **`Solution.lean` (required):** directly imports `TruthMines.Results.<Pkg>.Statement` (plus any internal proof modules) and proves public theorems `TruthMines.Results.<Pkg>.<name> : Claim.<name>` in exact 1-to-1 bijection with `Claim.<name>` (exact structural constant with exact universe parameters; no extra public theorems). Internal proof modules under `TruthMines/Results/<Pkg>/` may prove any classical helper lemmas that `Solution.lean` actually uses—without waiting for shared `Core` foundations or splitting them into a separate foundation PR—while avoiding duplication of existing Mathlib or `TruthMines/Core` modules.
- **Monotonic `module` adoption:** `Solution.lean` and proof helper files under `TruthMines/Results/<Pkg>/` must begin with `module` unless their transitive local imports include a pre-existing legacy non-`module` file outside `TruthMines/Core/` and `TruthMines/Results/` (permitted with a warning). Once any non-Core Lean file adopts `module`, removing `module` in a later PR is rejected.

Minimal Lean 4.35 template:

```lean
-- TruthMines/Results/MyResult/Statement.lean
module
public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace TruthMines.Results.MyResult

def Claim.main : Prop := ∀ n : ℕ, n + 0 = n

end TruthMines.Results.MyResult
```

```lean
-- TruthMines/Results/MyResult/Solution.lean
module
public import TruthMines.Results.MyResult.Statement

namespace TruthMines.Results.MyResult

public theorem main : Claim.main := fun n => Nat.add_zero n

end TruthMines.Results.MyResult
```

## External prior-art check

Before investing heavily in an external problem, before starting another PR toward the same parent problem, and again before marking a PR Ready, check primary literature, open and recent PRs (`gh pr list --state all --limit 50`), and relevant live sources for **both your exact claim and the parent open problem it advances** (including natural generalizations):

- **Literature & preprints:** [arXiv](https://arxiv.org/), [OpenAlex](https://openalex.org/), [Hexagon Math](https://hexagonmath.org/), [Zenodo](https://zenodo.org/), [AIRR](https://airr.science/)
- **Problem & formalization registries:** [Palomar Registry](https://palomar-registry.org/), [LeftToSolve](https://lefttosolve.com/), [Erdős Problems](https://www.erdosproblems.com/) ([`teorth/erdosproblems`](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)), [QIQCOP Zoo](https://qiqc-op.com/), [IsItSolved](https://isitsolved.com/), and [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Complete proofs and formalizations often appear first in personal GitHub repositories or on author pages before reaching registries or major indices; include them via topic-scoped web search or direct page fetches, and do not loop `gh search` or bulk-query the GitHub Search API. Inspect external Lean repositories only for mathematical status and statements—never copy non-MIT or unlicensed Lean code or docstrings into Truth Mines.

- **New-result PRs:** state in the PR body the parent open problem (if incremental), the closest known primary source, the exact mathematical delta, the date and scope checked, and any unchecked gaps. Unreachable external sites do not block Ready submission.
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
2. **Audit compiled Lean artifacts and axioms** for selected files under `TruthMines/` (helper-only modules pass by default; use narrow `Mathlib.*` imports). For `TruthMines/Results/<Pkg>/` packages, this also checks the `Statement.lean` / `Solution.lean` contract and prints the auto-expanded `claim_bodies`, `claim_definitions`, and `external_claim_deps` view:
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
