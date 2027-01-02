# Review Guidelines

These guidelines govern pull request review in Truth Mines alongside [AGENTS.md](AGENTS.md).

Mechanical gates (mergeability, restricted trust-boundary paths, CI builds, `sorry`/`native_decide`/axiom verification, and static leak scans) run automatically before Ready PR review. Focus human and LLM review on the judgments machines cannot make.

## Ready pull requests

First identify each changed path. For concepts and their landmarks, replace
items 1–2 with [concept review](#concept-review). Use the legacy rules for
`Core` and `Results`, including their side of a migration.


1. **External novelty.** Check first—before deep line-by-line auditing—that each claimed result is not already settled in the literature or a public preprint/formalization repository, duplicated elsewhere in this repository, or a reformulation or weakened consequence of a known theorem. Check the parent open problem (including natural generalizations) as well as the PR's specific delta independently—using your own search terms rather than relying solely on sources cited in the PR. Compare directly against the closest known result, distinguishing verified formalizations from unverified manuscripts: close as settled only when a verified or clearly valid prior work implies the claim, and request changes to audit and document the gap when an unverified public manuscript has plausible overlap.
2. **Significance and per-result bar (no bundling).** Apply the [AGENTS.md](AGENTS.md) significance bar to each claimed result individually. Technical novelty alone is not enough: compare the claimed advance against the closest known result and the central obstruction of the problem, and reject routine corollaries, minor parameter tweaks, or follow-up exercises picked from a recent preprint's closing remarks for quick completion. Each result must name, with its source, the external problem, conjecture, record, or published theorem it advances, and is judged against that statement. Building on this repository's machinery is welcome, but extending its own earlier results is not by itself significance. A qualifying headline does not carry bundled barriers, reductions, or side-lemmas that fail the bar on their own; drop them unless the headline proof uses them.
3. **Claim and model fidelity.** Verify that the exact types, quantifiers, hypotheses, and definitions in the Lean theorems match both the prose claims and the cited source's external problem or standard model. For packages under `TruthMines/Results/<Pkg>/`, audit `Statement.lean` (and any `Statement/*.lean`)—together with the kernel-expanded claim audit view when attached—to check every non-Mathlib, non-Core definition entering the claims directly against the cited source without chasing proof files. Reject toy proxies, silently weakened hypotheses, unproved literature hypotheses baked into structures or definitions, vacuous custom predicates lacking satisfiability witnesses, or materially overstated headlines.
4. **Verifier and certificate soundness.** For computational certificates or standalone verifiers, confirm that the verifier checks the actual claimed statement (not a circular or trivially satisfied check), audit any unformalized reduction or external bound bridging the finite check to the headline claim, sanity-check small instances when appropriate, and confirm that every required verifier actually ran rather than being silently skipped.
5. **Public repository hygiene.** Block any secret, credential, private infrastructure reference, or local absolute path missed by static checks.

### Consolidation pull requests

For a PR that reorganizes, extracts, or simplifies existing repository code without claiming a new external result or adding standalone foundation theorems, these checks replace items 1–2 (items 3–5 still apply). Any PR claiming a new result is reviewed under items 1–5 in full.

- **Used now and substantive.** Existing modules on `main` use any extracted code in the same PR (no unused helpers left behind), and the change removes real duplication, cross-package coupling, or heavy proof-engineering overhead—even within a single package (such as excessive shard splits, huge encoded tables, redundant local decision code, or extreme `maxHeartbeats` / `maxRecDepth` settings). Reject speculative abstractions, cosmetic churn, or partial lemmas split off from a stalled attempt.
- **Not already present.** Any extracted machinery does not duplicate an existing `TruthMines/Core` module or Mathlib.
- **Meaning and verification preserved.** No existing theorem statement or underlying definition changes meaning, and verification strength is not weakened (never replacing a Lean-kernel proof with an external certificate).

### Foundation pull requests

For a PR that claims **no new external result** and adds shared classical mathematics under `TruthMines/Core/`, these checks replace items 1–2 (items 3–5 still apply). Any PR claiming a new result is reviewed under items 1–5 in full. A `TruthMines/Results/<Pkg>/` PR may define faithful problem vocabulary in `Statement*.lean` and prove any classical helpers its headline proof uses inside the package without splitting off a foundation PR (while still avoiding duplication of Mathlib or `Core`). Elementary helpers enter `TruthMines/Core/` via Consolidation PRs once used on `main`, not as standalone foundation PRs.

- **Canonical graduate- or research-level theorem or construction.** Cite the exact standard graduate textbook or research monograph locator (or recognized named theorem) and corresponding Lean declaration(s). The PR must unconditionally prove a substantial standalone theorem—or complete a major construction with its well-definedness and essential properties—missing from Mathlib and `Core`, beyond undergraduate coursework, not a short consequence of existing declarations, and worth keeping on its own even if no follow-up PR ever arrives. Reject undergraduate exercises, bare definitions or scaffolding, auxiliary fragments valuable only for an unmerged future goal, and narrow specialty-paper results below the result bar.
- **Faithful, general-purpose definitions (trust-critical).** Result reviews trust `Core` definitions without re-auditing them, so audit every new public definition directly against the cited source. Prove under standard mathematical hypotheses using only standard Lean kernel axioms; reject toy proxies, vacuous predicates, problem-specific parameter restrictions, and classical theorems assumed as hypotheses, classes, or structure fields.
- **Canonical home, integrated, and no bundling.** Build directly on Mathlib and `Core` without duplicating existing public definitions, theorems, or modules. A concept's existing home wins: extend an existing `Core/` subtree in place rather than starting a parallel copy in another subject directory (relocate only via a Consolidation PR moving the whole subtree). Every non-headline declaration must either qualify on its own or support a qualifying theorem or its basic API.

Do **not** reject a foundation PR because the theorem is already known, nothing in the repository imports it yet, later stages of a larger theory remain unfinished, or it does not address an open problem. Give claims of relevance to famous conjectures no weight either way.

### Blocking vs. closing

Block (`REQUEST_CHANGES` or `CLOSE`) **only** for genuine defects under items 1–5 above (or the consolidation/foundation checks for consolidation or foundation PRs). Do **not** block merge over cosmetic or journal-style nits (citation formatting, minor stylistic phrasing that does not alter the mathematical claim, non-fatal warnings, optional catalog or README updates, or rebasing when the PR merges cleanly); approve and leave minor follow-ups as notes.

Use `REQUEST_CHANGES` only when concrete fixes can bring the PR above the merge bar. For new-result PRs, use `CLOSE` when the headline result is already settled, superseded, weaker than known results, or otherwise cannot clear the bar—citing the exact paper, repository module, or counterexample (and noting any reusable lemmas that could return alongside a qualifying result). For foundation PRs, use `CLOSE` only on concrete primary evidence that Mathlib or `Core` already contains the result, that it is a short derivation from existing declarations, or that no headline theorem or construction can clear the foundation bar (such as an undergraduate exercise or narrow specialty-paper result). When reviewers disagree, primary evidence establishing a fatal defect overrides an approval that missed it.

## Early feedback

For pre-PR early-feedback requests, give lightweight feedback without requiring builds or a formal verdict, and say plainly up front if primary evidence shows work should stop or pivot. Focus on:

1. **Prior art:** check external literature, public preprint/formalization repositories, and existing `TruthMines` modules first—covering both the specific target and any parent open problem (and note if external search was skipped).
2. **Soundness and specification risks:** spot counterexamples, false or weakened hypotheses, toy proxies, or quantifier slips.
3. **Reuse and routes:** point to existing `TruthMines/` modules or stronger proof strategies.
4. **Path to the merge bar:** identify the substantive gap remaining, and flag early if the target itself looks like a routine exercise or minor variant below the [AGENTS.md](AGENTS.md) significance bar. Do not suggest splitting off partial results, reductions, or obstructions that fail [AGENTS.md](AGENTS.md) on their own, and do not object merely because work is still in progress. Do not tell a new-result contributor that needed classical definitions or helper lemmas must wait for shared `Core` foundations or be split into separate foundation PRs; distinguish that non-prohibition from practical feasibility, and state plainly when a faithful self-contained formalization (not a proxy) still looks out of reach. For consolidation work, focus feedback on the consolidation checks instead of the result bar. For foundation work, focus feedback on whether the target clears the graduate/research-level canonical bar, trust-critical definition fidelity, reuse of existing Mathlib/`Core` types, and canonical directory placement.

## Concept review

Apply items 3–5 above to every change. For each concept claim, use its
contribution type below. A pure move is a consolidation. Verify the old
and new public declarations, definitions, affected uses, axiom sets and
source links. Do not ask for a new discovery to justify a migration.

- **Advance or boundary.** Check the exact question and parent independently.
  For a boundary claim, verify the weakened hypothesis and counterexample.
  Reject minor variations and unrelated bundled claims.
- **External formalization.** Check exact source version, rights, attribution,
  completeness and significance. An earlier paper can supply the result
  being formalized. Reject false priority claims or conditional results
  advertised as unconditional. Substantial established material needs no
  current consumer. Check Mathlib and the whole tree for existing coverage.
- **Unification.** Inspect two distinct concrete uses. Compare the hypotheses
  and proof obligations before and after. Two renamings of one example fail.
- **Bridge or consolidation.** Check reduction direction, model correspondence,
  non-vacuity, actual use and preservation of public meaning and proof strength.

Trace every local definition in a claim, including upstream Statements and
material once in Core. Inspect proof-valued fields, universes, certificate
boundaries and each pin. Reconstruct the public question without reading a
proof file. Treat historical records as data. Hold a pilot with missing or
unreadable evidence for maintainer review. Check the audited revision and
the paired Statement and Theorem in the claim report. If the view is
truncated, inspect the full JSON from the same CI run before approval.
Reject imports across layouts and direct use of another concept's Proof
files. The gateway re-exports only its own Statement and advertised theorems.
