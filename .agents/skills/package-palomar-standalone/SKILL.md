---
name: package-palomar-standalone
description: Package an audited TruthMines Lean 4 module into a standalone Lean 4.35.0 repository that passes Palomar mechanical preflight CI and is ready for Zenodo archival and Palomar registration. Use when turning a landed TruthMines/<Module>/ directory into an independent public release repository.
---

# Package a Standalone Palomar & Zenodo Repository

Turn a landed, independently audited `TruthMines/<Module>/` directory into a self-contained public Lean 4.35.0 repository passing Palomar Comparator and mechanical preflight CI.

## Repository Layout

Stage outside the main checkout (e.g. a temporary directory) and never modify `truth-mines` source files while packaging. Include:

- `lean-toolchain`: `leanprover/lean4:v4.35.0`
- `lake-manifest.json`: pin `mathlib` to `v4.35.0` (copy from an existing passing standalone release)
- `lakefile.toml`: `autoImplicit = false`, `relaxedAutoImplicit = false`, libs `Challenge`, `<Namespace>`, `Solution`, `defaultTargets = ["Challenge", "Solution"]`
- `Challenge.lean` and `<Namespace>/ChallengeDefs.lean`: **byte-identical** minimal imports and definitions for only the declarations referenced by the compared theorems. Drop `TruthMines.`, `Mining`, and `Questions.lean`.
- `<Namespace>.lean` and `Solution.lean` (`module` + `public import <Namespace>`)
- Every committed `.lean` file must start with `module` (doc comments after `module`), use `public import` and `@[expose] public section`, and stay under Palomar's line limits (`Challenge.lean` <= 1,000 lines and <= 100 KiB; all other `.lean` files <= 10,000 lines).
- `comparator.json`, `formalization.yaml` (v0.4), `.zenodo.json`, `README.md`, `PROOF.md`, `LICENSE`, `.gitignore`, `.github/workflows/palomar-preflight.yml`.

## Mandatory Checks Before Push

Run all Lean builds and comparator checks on a designated build host (never locally on a lightweight workstation).

1. **Zero warnings & zero `sorry` in `Solution`**:
   `lake build Challenge Solution` must compile cleanly with zero warnings in `<Namespace>` and `Solution`.
2. **Zero `_private` constants in `Challenge`**:
   Palomar compiles `Challenge.lean` under a renamed module (`PalomarCanonical<hash>.Challenge`), so any `_private.<Module>.*` helper synthesized by `omega`/`simp`/`decide` inside `Challenge.lean` definitions or instances breaks `lake comparator`. Inspect `env.header.moduleData[modIdx].constNames` for `Challenge` and require `0` `_private` constants; rewrite triggering terms using explicit Mathlib combinators or term-mode proofs.
3. **Standard axioms only**:
   Run `#print axioms` on every theorem in `comparator.json` via `Solution` and require only `{propext, Classical.choice, Quot.sound}` (no `sorryAx`, no `Lean.ofReduceBool`).
4. **Direct and renamed-module Comparator**:
   Run `lake comparator --inadvisably-no-sandbox --config comparator.json` (and `--paranoid` when feasible). Also copy `Challenge.lean` to a temporary `PalomarCanonicalTest/Challenge.lean`, build it, and run `lake comparator --inadvisably-no-sandbox` with `"challenge_module": "PalomarCanonicalTest.Challenge"`. Both must exit `0`; remove temporary files before committing.
5. **Metadata & leak audit**:
   - Validate `formalization.yaml` against `https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json`.
   - Validate `.zenodo.json`, `comparator.json`, and `lake-manifest.json` as strict JSON, and verify every cited DOI/arXiv ID live.
   - Grep the full repository tree for absolute paths, credentials, internal identifiers, and private infrastructure references; require zero matches.

## Publish & Release Sequence

1. Create the public GitHub repository and push `main` **with zero tags or releases**.
2. Watch `.github/workflows/palomar-preflight.yml` until `Palomar mechanical preflight` completes with `success`.
3. Ask the repository owner to enable the repository in Zenodo GitHub settings, then verify the active `release` webhook before cutting `v1.0.0` (so Zenodo mints Version + Concept DOIs on the first release).
4. Record the verified commit SHA and Zenodo DOIs in `BACKLOG.md` and queue the repository for Palomar submission.
