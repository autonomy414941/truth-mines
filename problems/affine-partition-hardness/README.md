# Minimum disjoint binary affine partition

Status: open for formalization and review.

Target: explicit-point and total-truth-table minimum disjoint affine partition. The graph reduction and finite checks are tracked in [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The known OR–AND–MOD minimization result allows overlap, unlike this target. The present reduction passes through simple subcubic independent set.

At the start of this turn, Lean checks the coordinate construction, incidence classification, three-flat exclusion, and the point-list threshold theorem. Planned next step: connect the constructed tagged points to the ordinary exhaustive Boolean truth table, through the verified separation bound and four-point geometry. Do not claim hardness for unrestricted circuits.

Session outcome: expanded the draft with a kernel-checked truth-table compression module. For a nonempty list of M fixed-width binary points, a single separating row list preserves zero/nonzero XOR on every pair and quartet and produces an indicator table of length at most 2(M²+M⁴). Exact table entries are also checked. Standard Lean axioms only; static submission gate passed. Results are on draft #540, commit 53895484.

Remaining: assemble the compressed geometric partition correspondence and the deterministic row algorithm's runtime account; the source independent-set hardness remains an external dependency. The proof does not apply to unrestricted circuits.
