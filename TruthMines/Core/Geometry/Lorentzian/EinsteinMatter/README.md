# Intrinsic Einstein curvature and contracted Bianchi identity

This classical foundation is formulated on the real pseudo-Riemannian
manifold and its actual smooth metric-compatible torsion-free covariant
connection. No vacuum field equation, coordinate ansatz, fixed dimension
or curvature symmetry is assumed as an extra input.

Reference: Sean M. Carroll, *Lecture Notes on General Relativity*,
[arXiv:gr-qc/9712019](https://arxiv.org/abs/gr-qc/9712019), §3
(Eqs. (3.87)–(3.96), the Bianchi identities, Ricci contraction and
Einstein tensor), and §4 (the Einstein equation). The sign convention
is the repository's (R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-
\nabla_{[X,Y]}Z), with `Ric(z,y) = tr (x ↦ R(x,y)z)`.

## Principal theorems

* `CurvatureOperator.ricciTensor_symmetric`: the intrinsic Ricci tensor
  is symmetric for any pseudo-Riemannian signature.
* `CurvatureHessian.second_bianchi_on_fields`: the actual covariant
  derivative of the curvature satisfies the second Bianchi identity,
  on arbitrary smooth local field germs.
* `CurvatureOperator.ricciRate_trace` and
  `CurvatureOperator.twice_contracted_bianchi_in_basis`: covariant
  differentiation commutes with the intrinsic trace, yielding the
  twice-contracted Bianchi identity in an arbitrary tangent basis.
* `CurvatureOperator.einsteinTensor_covariant_divergence_zero` and
  `CurvatureOperator.cosmologicalEinstein_covariant_divergence_zero`:
  the ordinary inverse-metric contraction of the actual covariant
  derivative of the Einstein tensor is zero, and the same holds after
  adding any constant cosmological term.
* `LorentzianMetric.einsteinEquation_iff_traceReversed`: the genuine
  Einstein equation with any constant cosmological parameter and
  coupling is equivalent to the standard trace-reversed equation for
  dimensions other than two. `LorentzianMetric.ricciTensor_dimension_two`
  and `LorentzianMetric.einsteinTensor_dimension_two_eq_zero` prove the
  exceptional two-dimensional geometric identity rather than assuming it.

The first-jet construction uses an actual chart and a local extension of
a tangent basis with vanishing covariant derivative at the point only.
The Gram matrix and its genuine inverse have zero first jet there;
neither is frozen on a neighborhood. The existing four-dimensional
normal-frame and curvature regularity callers are direct specializations.

This module does not assert the Einstein equations are solvable, nor does it
assert matter conservation independently of the matter field equations.

