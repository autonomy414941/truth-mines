# Minimum disjoint binary affine partition

Status: open for formalization and review. Work is tracked in [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The related OR–AND–MOD minimization result allows overlap. No claim concerns unrestricted circuits.

The kernel-checked development covers the graph encoding, incidence and plane classification, three-flat obstruction on the original support, the point-list threshold theorem, and polynomial-size truth-table compression. This session added an explicit two-way transport of partitions into singleton, line, and plane blocks. The inverse is used only on compressed support points, where the preserved pair tests give injectivity. The same compressed table now preserves every small-flat cost threshold simultaneously. Commit a0568a0b passed the local Lean audit with standard axioms and no warnings, and the static submission gate.

Remaining: carry the exclusion of three-flats across the compression and connect this block-cost theorem to ordinary affine partition and the deterministic row selection runtime. The NP/APX theorem for the source graph problem is an external dependency.
