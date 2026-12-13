# Review Guidelines

These guidelines govern pull request review in Truth Mines alongside [AGENTS.md](AGENTS.md).

Mechanical gates (mergeability, restricted trust-boundary paths, CI builds, `sorry`/`native_decide`/axiom verification, and static leak scans) run automatically before Ready PR review. Focus human and LLM review on the judgments machines cannot make.

## Ready pull requests

1. **External novelty.** Check first—before deep line-by-line auditing—that each claimed result is not already settled in the literature, duplicated elsewhere in this repository, or a reformulation or weakened consequence of a known theorem. Compare directly against the closest known result.
2. **Per-result bar (no bundling).** Apply the [AGENTS.md](AGENTS.md) significance bar to each claimed result individually. A qualifying headline does not carry bundled barriers, reductions, or side-lemmas that fail the bar on their own; drop them unless the headline proof uses them.
3. **Claim-to-Lean parity.** Verify that the exact types, quantifiers, hypotheses, and definitions in the Lean theorems match the prose claims. Reject toy proxies, silently weakened hypotheses, unproved literature hypotheses baked into structures or definitions, vacuous custom predicates lacking satisfiability witnesses, or materially overstated headlines.
4. **Verifier and certificate soundness.** For computational certificates or standalone verifiers, confirm that the verifier checks the actual claimed statement (not a circular or trivially satisfied check), sanity-check small instances when appropriate, and confirm that every required verifier actually ran rather than being silently skipped.
5. **Public repository hygiene.** Block any secret, credential, private infrastructure reference, or local absolute path missed by static checks.

### Blocking vs. closing

Block (`REQUEST_CHANGES` or `CLOSE`) **only** for genuine defects under items 1–5 above. Do **not** block merge over cosmetic or journal-style nits (citation formatting, minor README phrasing, non-fatal warnings, optional catalog or README updates, or rebasing when the PR merges cleanly); approve and leave minor follow-ups as notes.

Use `REQUEST_CHANGES` only when concrete fixes can bring the PR above the merge bar. Use `CLOSE` when the headline result is already settled, superseded, weaker than known results, or otherwise cannot clear the bar—citing the exact paper, repository module, or counterexample (and noting any reusable lemmas that could return alongside a qualifying result). When reviewers disagree, primary evidence establishing a fatal defect overrides an approval that missed it.

## Draft pull requests

Give lightweight early feedback without requiring builds or approving, requesting changes, merging, or closing. Focus on:

1. **Prior art:** flag already-settled literature or existing `TruthMines` modules early.
2. **Soundness and specification risks:** spot counterexamples, false or weakened hypotheses, toy proxies, or quantifier slips.
3. **Reuse and routes:** point to existing `TruthMines/` modules or stronger proof strategies.
4. **Path to the merge bar:** identify the substantive mathematical gap remaining. Do not suggest splitting off partial results, reductions, or obstructions that fail [AGENTS.md](AGENTS.md) on their own, and do not object merely because a Draft is still in progress.
