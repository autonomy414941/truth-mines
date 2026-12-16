# Minimum disjoint binary affine partition

Status: open for external review and complexity implementation. See [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The related OR–AND–MOD minimization theorem allows overlapping terms and is not the disjoint partition problem.

Latest outcome: a single Lean theorem now joins the explicit ordered subcubic graph, the exact independent-set/partition threshold for its compressed support, a full indicator truth table of polynomial length, and the absence of compressed three-frames. This additionally verifies the label-to-binary-list partition transfer. Commit e11b58e1 passed the local kernel audit with standard axioms, and static checks passed.

Remaining: deterministic conditional-expectation row selection is justified in prose, not as a machine-checked polynomial time theorem. The external source NP/APX-hardness theorem is cited. Draft status remains pending review of the precise relation to prior work and the computational account. No claim concerns general Boolean circuit lower bounds.
