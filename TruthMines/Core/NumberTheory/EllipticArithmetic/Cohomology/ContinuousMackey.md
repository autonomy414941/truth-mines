# The continuous cohomological double-coset formula

**Classical source:** J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, second edition, §1.5, Proposition 1.5.6
([p. 51](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=65)).
For a compact, locally compact ambient group, an open subgroup H, a closed subgroup K
and arbitrary discrete coefficient module A, in every degree the
restriction to K of transfer from H equals the sum over K\G/H of
restriction, conjugation and transfer from K ∩ tHt⁻¹ to K. All maps
are the native continuous cohomology maps and the existing transfer
through continuous Shapiro, not independently posited homomorphisms.

The coefficient action under conjugation uses multiplication by t and
the group map j ↦ t⁻¹jt. The subgroup of K is the stabilizer of the
actual left coset represented by t. Thus the quotient and
multiplicities are the native orbit/stabilizer decomposition; no
transversal property or double-coset formula is assumed.

## Entry points

* `ContinuousInnerConjugation.lean`: `nativeContinuousInnerConjugation`.
  On the genuine locally constant equivariant homogeneous tuples, the
  inner operation is right translation. The existing simplex prism
  supplies its homotopy to the identity.
* `ContinuousMackeyCosets.lean`: `mackeyIntersection`,
  `mackeyConjugation`, `mackeyOrbitEquiv`, `mackeyCoinducedMap`,
  `mackeyTrace_apply`. The orbit trace decomposition is a finite sum
  over actual cosets using Mathlib's orbit-stabilizer and class formula.
* `ContinuousMackeyFormula.lean`:
  `continuousMackeyShapiro`, `continuousCorestriction_mackey_closed`.
  The orbit coefficient maps commute with the native Shapiro maps by
  the inner conjugation theorem. This proves the standard open/closed
  double-coset identity in every cohomological degree.
* `ContinuousTransferTower.lean`: `relativeOpenSubgroupEquiv`,
  `coinducedTowerMap`, `transferTowerCosetEquiv`,
  `coinducedTowerTrace`. Nested subgroup traces use the actual
  product decomposition of the quotient tower.
* `ContinuousMackeyFormula.lean` also proves
  `continuousShapiro_natural`, `continuousCorestriction_natural`,
  `continuousTowerShapiro` and `continuousCorestriction_transitive`.
  The usual tower and coefficient functoriality identities therefore
  concern the same native restriction and transfer operators.

The existing `nativeOpenSubgroupRestriction` is the specialization
of `nativeSubgroupRestriction`. The previous coefficient-only tuple
comparison is likewise the identity-group specialization of the
actual native group-and-coefficient comparison. No second definition
of continuous cohomology or transfer is introduced. The degree-zero
norm and the previously verified corestriction-restriction index
identity remain unchanged.

This package establishes the double-coset, tower and coefficient
naturality laws, not the further compatibility with the connecting
morphism of a short exact coefficient sequence.
