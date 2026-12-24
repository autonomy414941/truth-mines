# Review Guidelines

These guidelines govern pull request review in Truth Mines alongside [AGENTS.md](AGENTS.md).

Mechanical gates (mergeability, restricted trust-boundary paths, CI builds, `sorry`/`native_decide`/axiom verification, and static leak scans) run automatically before Ready PR review. Focus human and LLM review on the judgments machines cannot make.

## Ready pull requests

1. **External novelty.** Check first—before deep line-by-line auditing—that each claimed result is not already settled in the literature, duplicated elsewhere in this repository, or a reformulation or weakened consequence of a known theorem. Compare directly against the closest known result.
2. **Significance and per-result bar (no bundling).** Apply the [AGENTS.md](AGENTS.md) significance bar to each claimed result individually. Technical novelty alone is not enough: compare the claimed advance against the closest known result and the central obstruction of the problem, and reject routine corollaries, minor parameter tweaks, or follow-up exercises picked from a recent preprint's closing remarks for quick completion. Each result must name, with its source, the external problem, conjecture, record, or published theorem it advances, and is judged against that statement. Building on this repository's machinery is welcome, but extending its own earlier results is not by itself significance. A qualifying headline does not carry bundled barriers, reductions, or side-lemmas that fail the bar on their own; drop them unless the headline proof uses them.
3. **Claim and model fidelity.** Verify that the exact types, quantifiers, hypotheses, and definitions in the Lean theorems match both the prose claims and the cited source's external problem or standard model. For packages under `TruthMines/Results/<Pkg>/`, audit `Statement.lean` (and any `Statement/*.lean`)—together with the kernel-expanded claim audit view when attached—to check every non-Mathlib, non-Core definition entering the claims directly against the cited source without chasing proof files. Reject toy proxies, silently weakened hypotheses, unproved literature hypotheses baked into structures or definitions, vacuous custom predicates lacking satisfiability witnesses, or materially overstated headlines.
4. **Verifier and certificate soundness.** For computational certificates or standalone verifiers, confirm that the verifier checks the actual claimed statement (not a circular or trivially satisfied check), audit any unformalized reduction or external bound bridging the finite check to the headline claim, sanity-check small instances when appropriate, and confirm that every required verifier actually ran rather than being silently skipped.
5. **Public repository hygiene.** Block any secret, credential, private infrastructure reference, or local absolute path missed by static checks.

### Consolidation pull requests

For a PR that claims **no new result**, these checks replace items 1–2 (items 3–5 still apply). Any PR claiming a new result is not a consolidation and is reviewed under items 1–5 in full.

- **Used now and substantive.** Existing modules on `main` use any extracted code in the same PR (no unused helpers left behind), and the change removes real duplication, cross-package coupling, or heavy proof-engineering overhead—even within a single package (such as excessive shard splits, huge encoded tables, redundant local decision code, or extreme `maxHeartbeats` / `maxRecDepth` settings). Migrating an existing legacy top-level package `TruthMines/<Pkg>/` into `TruthMines/Results/<Pkg>/` (`Statement.lean` + `Solution.lean`) or adopting `module` headers without claiming a new result also qualifies as consolidation. Reject speculative abstractions, cosmetic churn, or partial lemmas split off from a stalled attempt.
- **Not already present.** Any extracted machinery does not duplicate an existing `TruthMines/Core` module or Mathlib.
- **Meaning and verification preserved.** No existing theorem statement or underlying definition changes meaning, and verification strength is not weakened (never replacing a Lean-kernel proof with an external certificate).

### Foundation pull requests

For a PR that claims **no new external result** and adds shared classical infrastructure under `TruthMines/Core/`, these checks replace items 1–2 (items 3–5 still apply). Any PR claiming a new result is reviewed under items 1–5 in full. A separate foundation PR is required only when submitting classical infrastructure without a qualifying new result; a self-contained `TruthMines/Results/<Pkg>/` PR may define faithful (non-proxy) problem vocabulary in `Statement*.lean` and prove any classical helper lemmas its headline proof actually uses inside the package—even when those topics overlap `TruthMines/Core/FOUNDATIONS.md`—without waiting for or splitting off a foundation PR (while still avoiding duplication of existing Mathlib or `TruthMines/Core` modules).

- **Approved track on `main`.** The PR targets an active track already listed in [TruthMines/Core/FOUNDATIONS.md](TruthMines/Core/FOUNDATIONS.md) on `main`, stays within its declared scope and namespace, and does not self-approve a new track. Reject unapproved foundation PRs.
- **Substantive established theorem, not scaffolding.** The PR unconditionally proves at least one substantive theorem from the cited standard literature (matching standard mathematical definitions with no toy proxies, vacuous predicates, or unproved classical hypotheses baked into structures). Reject bare definitions, speculative abstractions, or partial lemmas split off from a stalled attempt.
- **Integrated and non-duplicative.** The PR connects to existing `TruthMines/Core` types and earlier modules in the same track without duplicating existing Mathlib or `Core` public definitions, theorems, or modules.

### Blocking vs. closing

Block (`REQUEST_CHANGES` or `CLOSE`) **only** for genuine defects under items 1–5 above (or the consolidation/foundation checks for consolidation or foundation PRs). Do **not** block merge over cosmetic or journal-style nits (citation formatting, minor stylistic phrasing that does not alter the mathematical claim, non-fatal warnings, optional catalog or README updates, or rebasing when the PR merges cleanly); approve and leave minor follow-ups as notes.

Use `REQUEST_CHANGES` only when concrete fixes can bring the PR above the merge bar. Use `CLOSE` when the headline result is already settled, superseded, weaker than known results, or otherwise cannot clear the bar—citing the exact paper, repository module, or counterexample (and noting any reusable lemmas that could return alongside a qualifying result). When reviewers disagree, primary evidence establishing a fatal defect overrides an approval that missed it.

## Early feedback

For pre-PR early-feedback requests, give lightweight feedback without requiring builds or a formal verdict, and say plainly up front if primary evidence shows work should stop or pivot. Focus on:

1. **Prior art:** check external literature and existing `TruthMines` modules first (and note if external search was skipped).
2. **Soundness and specification risks:** spot counterexamples, false or weakened hypotheses, toy proxies, or quantifier slips.
3. **Reuse and routes:** point to existing `TruthMines/` modules or stronger proof strategies.
4. **Path to the merge bar:** identify the substantive gap remaining, and flag early if the target itself looks like a routine exercise or minor variant below the [AGENTS.md](AGENTS.md) significance bar. Do not suggest splitting off partial results, reductions, or obstructions that fail [AGENTS.md](AGENTS.md) on their own, and do not object merely because work is still in progress. Do not tell a new-result contributor that needed classical definitions or helper lemmas must wait for `TruthMines/Core/FOUNDATIONS.md` or be split into separate foundation PRs; distinguish that non-prohibition from practical feasibility, and state plainly when a faithful self-contained formalization (not a proxy) still looks out of reach. For consolidation work, focus feedback on the consolidation checks instead of the result bar. For foundation work, focus feedback on track alignment, faithful standard definitions, reuse of existing `Core`/Mathlib, and interface compatibility with the track's downstream targets.
