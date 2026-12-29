# Finite-dimensional linear isometries

- [InvariantForm.lean](InvariantForm.lean): Auerbach's invariant positive definite symmetric form
  for finite-dimensional real normed spaces, with a dimension-only lower bound obtained by
  averaging the dual unit ball; bounded groups, the original finite-rank displacement predicate,
  invariant subspaces, and the symmetric eigenvector lemma.
- [Averaging.lean](Averaging.lean): Euclidean coordinates for a positive definite form, an
  isometry-invariant Euclidean model; a common fixed point in the closed convex hull of a bounded
  nonempty set for every linear isometry mapping the set into itself; and the half-dimension
  rank bound for a nonempty multiplicatively closed family with no common nonzero fixed vector.

The mathematical statements and proofs are consolidated from the existing
[MazurRotationFiniteRankIsometry](../../../Results/MazurRotationFiniteRankIsometry/README.md)
and
[HereditarilyIndecomposableIsometries](../../../Results/HereditarilyIndecomposableIsometries/README.md)
packages. The shared finite-rank predicate also removes their former proof-module dependency.
No additional result is claimed.
