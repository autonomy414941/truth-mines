# Upper bound for two-dimensional oriented site percolation

Status: solved

## Target

Lower the critical probability upper bound for independent oriented site percolation with steps east and north on the square lattice. The 1994 Balister–Bollobás–Stacey bound is 0.7491 as reviewed by [Hartarsky and Szabó, Section 5.7.2](https://arxiv.org/pdf/2103.15621v1). Numerical estimates are near 0.70549.

## Central gap

Need a positive survival bound uniform in time. At 577/800 = 0.72125, survival conditional on one wet origin is at least one half. This closes about 64% of the gap between the old rigorous upper bound and the numerical estimate. The exact critical value remains open.

## Ruled out

- Argument: the 0.72599 printed in the abstract of the 1993 paper is explicitly corrected in the later literature. Compare against both values.
- Argument: a bond calculation with the same p does not transfer directly. A child of two wet parents in the site model is wet with probability p.
- Computation: a one-generation single-bit test failed at 0.8, with tight cases including long wet intervals. This rules out that fit only.
- Computation: apparent two-generation fits down to 0.71 omitted a band in the matrix commutator. Extending the support past the full correction range produced negative entries in those tables. The current proof covers the full support.
- Computation: the selected witness has negative local drift at 0.69.

## Result and provenance

The [oriented bond proposal](https://github.com/lefttosolve2/open-math-agents/pull/295318) uses a related two-generation method. Here the site transition depends only on the OR of adjacent bits. Conditional on the intermediate bits, each output factor can be averaged separately. This leaves only two spatial channel states.

Use a matrix-product potential over a half-line with common diffusive tails. A weighted interval cone replaces coordinatewise positivity. The cone generators are the origin vector and the first k positive coordinates with weights i−9/20. A Green kernel, a band of diagonals and a finite corner correction indexed by two original bits and an intermediate bit give a mixed value across a cut. The drift is the sum of its local increments. A four-bit left context, three transitions on the right, and variable conductances at the bottom of the half-line give the final fit.

- Lean: the residual vanishes outside a 12 by 12 square because the transfers preserve height and share a stencil in the tail. The finite hypotheses imply nonnegative drift for all rows, hence the survival and critical-probability bounds.
- Computation: independent integer replay of the finite hypotheses verifies 278528 local comparisons, including 243218 strict. Direct enumeration for lengths 1 through 11 confirms reversal invariance and positive drift on every input containing a wet site.
- Argument: identification of the infimum of finite survival probabilities with infinite-path probability uses continuity from above and finite branching.

## Next

Further progress toward the exact threshold may need a richer matrix product or a multi-scale construction.

## Branch / PR

oriented-site-survival, [PR 584](https://github.com/tomato414941/truth-mines/pull/584), merged after both independent reviews and CI passed.
