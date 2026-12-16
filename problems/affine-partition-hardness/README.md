# Minimum disjoint binary affine partition

Status: open for formalization and review.

Target: explicit-point and total-truth-table minimum disjoint affine partition. The graph reduction and finite checks are tracked in [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The known OR–AND–MOD minimization result allows overlap, unlike this target. The present reduction passes through simple subcubic independent set.

At the start of this turn, Lean checks the coordinate construction, incidence classification, three-flat exclusion, and the point-list threshold theorem. Planned next step: connect the constructed tagged points to the ordinary exhaustive Boolean truth table, through the verified separation bound and four-point geometry. Do not claim hardness for unrestricted circuits.
