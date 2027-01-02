# AGENTS.md

- Change this file only when the user asks for a change, or when you propose a change and the user approves it.
- Keep finding truths. When you solve a problem, treat it as one result and go on to the next question.
- Aim at hard, significant problems across mathematics and the exact theoretical sciences rather than easy exercises chosen for quick completion. Merge a result only when it directly advances an external open problem, conjecture, or best-known record (or establishes a theorem whose significance rests on the literature outside this repository)—not routine corollaries, minor parameter tweaks, or weakened side-lemmas invented to salvage a stalled attempt. Stopping without a commit after recording an obstruction is better than merging filler.
- A consolidation PR moves, generalizes, deduplicates, or substantially simplifies existing code (including within a single package) and claims no new result; it need not meet the result bar above. Merge it only when existing modules on main use any extracted code in the same PR (with no unused additions), no existing theorem statement or underlying definition changes meaning, and verification strength is not weakened (never replacing a Lean-kernel proof with an external certificate). Adding or updating a Lake dependency requires the user's approval.
- A foundation PR adds reusable, established graduate- or research-level mathematics under `TruthMines/Core/` and claims no new external result; it need not meet the result bar above. Merge it only when it unconditionally proves a substantial standalone theorem (or completes a major construction with its well-definedness and essential properties) from a standard graduate textbook, research monograph, or recognized named theorem missing from Mathlib and `TruthMines/Core/`, uses faithful general-purpose definitions extending Mathlib and `Core` without duplication, and satisfies the foundation checks in [REVIEW.md](REVIEW.md). Judge the mathematics in the PR itself; do not require an open-problem link or a current downstream consumer.
- Merge a claim to main only when its proof is machine-checked (in Lean 4 by default, or via an independently checked proof certificate when kernel verification is infeasible or impractical).
- Write project documentation in English.
- Follow [CONTRIBUTING.md](CONTRIBUTING.md) for pull request, prior-art, and verification workflows, and [REVIEW.md](REVIEW.md) for review criteria.

## Concept submissions (proposed, inactive until dual admission)

Apply this section only to concept paths after the maintainer cutover
in [the migration plan](https://github.com/tomato414941/truth-mines/blob/ae427079c1ebcaeaa06b7b30dcb3a421a17d6985/docs/concept-migration.md). Current rules still
govern all legacy files, even in a mixed change.

- Require each advertised claim to deliver a substantive external advance,
  a sharp counterexample to a meaningful weakening, faithful verification
  of a significant external result, or a missing unconditional theorem or
  major construction at graduate or research level.
- Alternatively, demonstrate a unification that simplifies arguments in
  two distinct concrete concepts or domains, an exact reduction with an
  application or a substantive consolidation. Preserve all existing meanings
  and verification strength. Reject idle abstractions and minor variations.
- Keep ownership independent of discovery history. Preserve licenses,
  attribution, primary-source searches, the standard Lean axiom policy,
  certificate controls and maintainer review of trusted infrastructure.
  Changing Lake dependencies still requires user approval.
