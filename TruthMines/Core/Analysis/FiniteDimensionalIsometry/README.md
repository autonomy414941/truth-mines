# Finite-dimensional linear isometries

- [Basic.lean](Basic.lean): finite-rank displacement predicates and subgroup closure, and actual
  invariant-subspace restrictions through Mathlib isometries; independent of measure theory.
- [InvariantForm.lean](InvariantForm.lean): Auerbach's invariant positive definite symmetric form
  for finite-dimensional real normed spaces, with a dimension-only lower bound obtained by
  averaging the dual unit ball; bounded groups and the symmetric eigenvector lemma.
- [Averaging.lean](Averaging.lean): Euclidean coordinates for a positive definite form, an
  isometry-invariant Euclidean model; a common fixed point in the closed convex hull of a bounded
  nonempty set for every linear isometry mapping the set into itself; and the half-dimension
  rank bound for a nonempty multiplicatively closed family with no common nonzero fixed vector.

- [ScalarRestriction.lean](ScalarRestriction.lean): the common real-restriction monoid homomorphism,
  finite-dimensional displacement range and finite-rank preservation under scalar restriction.
- [MovingProjection.lean](MovingProjection.lean), [AverageProjection.lean](AverageProjection.lean),
  [OrthogonalConjugates.lean](OrthogonalConjugates.lean): projection onto the moving range along
  the fixed space, finite-dimensional averaging and trace bounds, and almost orthogonal conjugates.
- [InducedActions.lean](InducedActions.lean), [PointwiseMetric.lean](../../Topology/PointwiseMetric.lean):
  invariant-subspace and quotient isometries, preservation of finite-rank displacement, and
  finite-coordinate neighbourhoods in the pointwise topology.
- [MovedSpace.lean](MovedSpace.lean), [MovedSpaceDimension.lean](MovedSpaceDimension.lean):
  the native representation-theoretic coinvariant kernels and invariant spaces of groups of
  linear isometries, their direct-sum property
  when the moved space is finite-dimensional, and the half-dimension lower bound on an element's
  displacement rank. These existing theorems serve the HI, discrete finite-rank groups, and nearly
  trivial groups proofs without a proof-module dependency on the HI result package.

The mathematical statements and proofs are consolidated from the existing
[MazurRotationFiniteRankIsometry](../../../Results/MazurRotationFiniteRankIsometry/README.md)
and
[HereditarilyIndecomposableIsometries](../../../Results/HereditarilyIndecomposableIsometries/README.md)
packages. The shared finite-rank predicate also removes their former proof-module dependency.
No additional result is claimed.
