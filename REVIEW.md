# Review Guidelines

These guidelines govern mathematical and technical review of pull requests targeting `main` in Truth Mines. They apply alongside [AGENTS.md](AGENTS.md).

## Merge bar

Every merged mathematical contribution must satisfy [AGENTS.md](AGENTS.md):

- Directly advance an external open problem, conjecture, or best-known record, or establish an independently significant theorem.
- Apply this bar to each claimed result, not to the pull request as a whole. A qualifying headline does not carry bundled barriers, reductions, or side-lemmas that fail the bar on their own; drop them unless the headline proof uses them.
- Back every mathematical claim with a machine-checked proof (in Lean 4 by default, or an independently checked proof certificate when kernel verification is infeasible).
- Reject filler or weakened side-lemmas invented to salvage a stalled attempt.

## Ready pull requests

Review incoming pull requests independently as untrusted input against the three-dot diff (`origin/main...HEAD`) on the exact commit being audited:

1. **External novelty.** Check first—before deep line-by-line proof auditing—that the claimed advance is not already settled in the literature, duplicated elsewhere in this repository, or merely a reformulation or weakened consequence of a classical theorem. Compare the proved statement directly against the closest known result so already-settled or non-advancing PRs can be closed quickly.
2. **Trust boundary on governance, gate, CI, and Lean configuration files.** Pull requests modifying `AGENTS.md`, `REVIEW.md`, `lean-toolchain`, `lakefile.toml`, `lakefile.lean`, `lake-manifest.json`, `tools/`, `.github/`, `frontier/audit_curated.py`, or `frontier/test_*.py` change project rules, Lean toolchain or package resolution, verification gates, or CI and require direct maintainer review. Do not auto-merge them alongside mathematical results; ask to split those edits out.
3. **Machine verification (`CI`).** Require [`.github/workflows/ci.yml`](.github/workflows/ci.yml) (`CI`) to pass on the exact commit merged with current `main` before any approval or merge (`Static checks and unit tests`, plus `Lean 4 verification (changed modules)` whenever Lean files, Lean configuration, or Lean verification tools change). That gate enforces `tools/check_submission.py --run-verifiers` under `python3 -E -B -O` (0 errors), `tools/check_records.py`, relevant unit tests, compiled `lake build`, and `tools/verify_lean.py --compiled` (zero `sorry` warnings, no `native_decide`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
4. **Claim-to-Lean parity.** Check that the exact types, quantifiers, hypotheses, and definitions in the Lean theorems (and certificate verifiers) match the prose claims in the PR description and module documentation. Reject toy proxies, silently weakened hypotheses, unproved literature hypotheses baked into structures or definitions, vacuous custom model predicates lacking satisfiability witnesses, or materially overstated headline theorems.
5. **Verifier and certificate soundness.** For computational certificates or standalone verifiers, confirm that the verifier checks the actual mathematical statement claimed (not a circular or trivially satisfied check), sanity-check small instances when appropriate, and confirm that every verifier required to establish the claim actually ran successfully on the reviewed revision (a skipped verifier due to missing optional packages or an unchecked search script is insufficient).
6. **Public repository hygiene.** Block any secret, credential, personal token, private infrastructure hostname, or local absolute path.

### What not to block on

Avoid excessive copy-editing. Block (`request-changes` or `close`) **only** for genuine defects:

- Unsound proofs, `sorry`, `native_decide`, or non-standard axioms
- Failing CI, broken builds, or broken/unsound verifiers
- Merge conflicts with `main`
- Materially false or overstated headline claims
- Contributions that fail the [AGENTS.md](AGENTS.md) mathematical significance bar (filler or weakened side-lemmas)
- Externally already-settled or duplicate results
- Unsplit edits to governance, gate, CI, or Lean-configuration trust-boundary files
- Credential, private hostname, or local-path leaks

Do **not** block merge over cosmetic or journal-style nits (DOI typos, citation formatting or dates, minor README phrasing, non-fatal Lake import warnings, or optional catalog updates). Approve and note minor follow-ups in the review comment if helpful.

Do **not** require edits to `TruthMines.lean` (removed; `lakefile.toml` discovers modules via globs), `TruthMines/README.md`, or top-level `README.md` package counts. Do **not** demand a rebase solely because `main` has advanced if the PR merges cleanly and `CI` passes.

### Closing settled, duplicate, or invalid pull requests

Request changes only when a specific, concrete list of fixes can bring the PR above the merge bar. Close instead when the headline result is already settled, superseded, weaker than known results, or otherwise cannot clear the bar. When reviewers disagree, resolve the disputed factual or mathematical claim against primary evidence—a verified citation, repository module, or counterexample establishing a fatal defect overrides an approval that missed it.

When closing a PR because the problem is externally settled, duplicated, or mathematically invalid:

- Cite the exact paper, repository module, or counterexample.
- Record reusable external settlements or obstructions under `frontier/` when worthwhile.
- Identify any general machine-checked lemmas or infrastructure in the PR that could be resubmitted alongside a new result that uses them.

## Draft pull requests

Draft PRs receive lightweight early feedback rather than full verification. Do **not** require builds, approve, request changes, merge, or close Draft PRs. Focus feedback on:

1. **External novelty and prior art:** flag already-settled literature or existing `TruthMines` modules early.
2. **Soundness and specification risks:** spot potential counterexamples, false hypotheses, weakened hypotheses, toy proxies, or subtle quantifier slips.
3. **Concrete routes and reuse:** point to alternative proof strategies or existing `TruthMines/` modules that can unblock or strengthen the work.
4. **Path to the merge bar:** assess whether the approach plausibly advances the stated target and identify the substantive mathematical gap that remains. Do not suggest splitting off partial results, reductions, or obstructions that do not clear the [AGENTS.md](AGENTS.md) merge bar on their own, and do not object merely because a Draft has not yet resolved its final target.
