# Smooth matrix calculus

For actual finite matrices with entrywise regularity over a nontrivially normed
coefficient field (the field of differentiation can be different; inversion
requires complete coefficients):

* [Basic.lean](Basic.lean): `contDiffAt_det`, `contDiff_det` use the native determinant expansion and finite products. `contDiffAt_inv_entry`, `contDiff_inv_entry` use smooth inversion in the complete matrix normed algebra, requiring nonzero determinant, and extract actual entries.
* [Manifold.lean](Manifold.lean): `contMDiffAt_det` and `contMDiffAt_inv_entry` transfer the ordinary calculus through the native finite-product chart map.

Use this API for pointwise or global smoothness and for manifolds, including
real differentiation of complex matrices. The entrywise interface is used
by the theta-kernel, Chern and obstruction constructions.
For analyticity over one field, use
[AnalyticMatrix](../../NumberTheory/Transcendence/Shared/AnalyticMatrix.lean).
The real setwise [coordinate calculus](../../Geometry/Lorentzian/CoordinateCalculus.lean)
also treats arbitrary sets, not just the pointwise or global cases.
[ChernGramMetric](../../AlgebraicGeometry/Hodge/ChernWeil/ChernGramMetric.lean)
uses native smooth inversion of whole Gram-matrix families.
