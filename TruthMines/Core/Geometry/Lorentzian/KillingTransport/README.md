# Intrinsic Killing transport and rigidity

This package formalizes the classical Killing transport equation and
first-jet determination on connected smooth pseudo-Riemannian manifolds.
It obtains the sharp ten-dimensional bound for Killing fields in
dimension four. The classical source for the transport and dimension
theorems is S. Aretakis, *Lecture Notes on General Relativity*,
[§5.6, Lemma 5.6.1 (5.29) and Corollary 5.6.1](https://web.math.princeton.edu/~aretakis/columbiaGR.pdf#page=87).
The proof uses the actual smooth metric, covariant derivative and
curvature in the existing Core manifold interface. It assumes neither
analyticity nor complete geodesics.

* [Prolongation.lean](Prolongation.lean) proves the second covariant
  derivative identity `killing_second_covariant_derivative`, using the
  Killing equation, metric compatibility, torsion-freeness, and the
  curvature symmetries.
* [CoordinateJet.lean](CoordinateJet.lean) obtains both halves of the
  homogeneous first-jet system for a smooth Killing field in an arbitrary
  maximal-atlas chart; all coefficients come from the same connection
  and curvature. The finite covariant differentiation rule is shared
  with the existing null-optical trace calculation.
* [AnalyticJet.lean](AnalyticJet.lean) and
  [LocalUniqueness.lean](LocalUniqueness.lean) combine actual coordinate
  regularity with the existing affine-germ derivative-bound lemma. The
  zero-jet germ theorem requires no extra uniqueness hypothesis.
* [GlobalRigidity.lean](GlobalRigidity.lean) propagates zero jets over a
  preconnected manifold and proves `killing_eq_of_first_jet`. The
  real submodule `killingSubmodule` is exactly the smooth fields
  satisfying the intrinsic Killing equation for the given Levi-Civita
  connection.
* [Dimension.lean](Dimension.lean) proves `killing_dimension_le`:
  four value coordinates and six independent lowered skew derivative
  components determine every smooth Killing field on a nonempty
  connected four-dimensional Lorentzian manifold.
* [Minkowski.lean](Minkowski.lean) constructs actual affine Killing
  fields realizing arbitrary admissible jet coordinates on standard
  flat spacetime (`flat_killing_jet_surjective`), and proves
  `flat_killing_dimension_eq_ten`. Thus the dimension bound is attained
  in the same metric and connection interface.

These are classical differential-geometric results, not assertions of
new mathematical novelty or proofs of global black-hole rigidity. For
related formal work, see
[PseudoRiemannian.Basic.Geodesic](https://github.com/drdedge/pseudo-riemannian-lean/blob/main/PseudoRiemannian/Basic/Geodesic.lean),
which establishes Killing conservation along coordinate geodesics. This
package instead proves the determined intrinsic first-jet system and
its global uniqueness.
