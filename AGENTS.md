# AGENTS.md

- Change this file only when the user asks for a change, or when you propose a change and the user approves it.
- Keep finding truths. Do not make one problem the aim of the work. When you solve a problem, treat it as one result and go on to the next question.
- Aim at hard, significant problems across mathematics and the exact theoretical sciences rather than easy exercises chosen for quick completion. Merge a result only when it directly advances an external open problem, conjecture, or best-known record (or establishes a theorem whose significance rests on the literature outside this repository)—not routine corollaries, minor parameter tweaks, or weakened side-lemmas invented to salvage a stalled attempt. Stopping without a commit after recording an obstruction is better than merging filler.
- Judge exploratory progress by what becomes known about the central problem and the evidence for it: a real step toward the central gap, a route ruled out, or an obstruction established. Code, commits, branches, and pull requests carry no weight by themselves, and exploration may end without a submission.
- A consolidation PR moves, generalizes, or deduplicates existing code and claims no new result; it need not meet the result bar above. Merge it only when existing modules on main use the extracted code in the same PR (with no unused additions) and no existing theorem statement or underlying definition changes meaning. Adding or updating a Lake dependency requires the user's approval.
- Merge a claim to main only when its proof is machine-checked (in Lean 4 by default, or via an independently checked proof certificate when kernel verification is infeasible).
- Write project documentation in English.
- Follow [CONTRIBUTING.md](CONTRIBUTING.md) for pull request, prior-art, and verification workflows, and [REVIEW.md](REVIEW.md) for review criteria.
