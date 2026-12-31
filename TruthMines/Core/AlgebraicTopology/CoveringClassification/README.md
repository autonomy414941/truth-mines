# Classification of Covering Spaces, Universal Covers, and Deck Transformation Groups

Pure-MIT, unconditional Lean 4 formalization of the classification theory of covering spaces,
existence of universal and subgroup covering spaces, and structure theory of deck transformation
groups (`namespace TruthMines.Core.AlgebraicTopology.CoveringClassification`).

## Scope and Relationship to Mathlib and Existing Core Modules

Mathlib v4.35.0 provides the basic covering-map definitions (`IsCoveringMap`, `IsEvenlyCovered`),
path and homotopy lifting, the general lifting criterion
(`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` in `Mathlib.Topology.Homotopy.Lifting`),
the deck transformation group `deck p` (`Mathlib.Topology.Covering.Deck`), quotient covering maps
(`IsQuotientCoveringMap` in `Mathlib.Topology.Covering.Quotient`), path subpaths
(`Mathlib.Topology.Subpath`), and `LocallyContractibleSpace`
(`Mathlib.Topology.Homotopy.LocallyContractible`).

Within `TruthMines/Core/`, the Apache-2.0 curve-period modules
`TruthMines/Core/NumberTheory/Transcendence/Curves/Paths/Covering.lean` and
`TruthMines/Core/NumberTheory/Transcendence/Curves/Paths/TopRealize.lean` separately formalize
simply-connected base trivialization (`Covering.trivial_of_simplyConnected`), local path-connectedness
transfer (`Covering.locallyPath`), and covering-space realization of path actions
(`PathAction.exists_covering`). To stay pure MIT and independent of `NumberTheory/Transcendence/`,
this package does not import those files and intentionally omits simply-connected base trivialization.

This package adds the general-purpose algebraic-topology layer missing from both Mathlib v4.35.0 and
`TruthMines/Core/`:
- Deck transformation group structure (`deck p ≃* (N(H) ⧸ H)ᵐᵒᵖ`) and normal/Galois covering
  characterization (Hatcher Prop. 1.39).
- The standard weak `SemilocallySimplyConnectedSpace` hypothesis (bridged from Mathlib's
  `LocallyContractibleSpace`) and universe-polymorphic construction of `SubgroupCover X x₀ H`
  realizing any subgroup `H ≤ π₁(X, x₀)` (Hatcher Prop. 1.36) together with the simply connected
  universal cover `UniversalCover X x₀` (Hatcher §1.3, pp. 63–65).
- The Galois classification bijections for pointed and unpointed connected covering spaces
  (Hatcher Prop. 1.37 & Thm. 1.38) and uniqueness of the universal cover.

## Modules and Main Theorems

| Module | Headline Definitions & Theorems | Reference |
|---|---|---|
| `DeckGroup.lean` | `isCancelSMul_deck`, `range_mapOfEq_monodromy`, `deckEquivNormalizerQuotient`, `normal_range_iff_isPretransitive_deck`, `normal_range_iff_isQuotientCoveringMap` (over path-connected base), `deckEquivQuotientOfNormal`, `deckEquivFundamentalGroupOp` | Hatcher Prop. 1.39; Munkres Thm. 81.2 |
| `SubgroupCovering.lean` | `SemilocallySimplyConnectedSpace`, `LocallyContractibleSpace.toSemilocallySimplyConnectedSpace`, `SubgroupCover X x₀ H`, `SubgroupCover.isCoveringMap_proj`, `SubgroupCover.range_mapOfEq_proj`, `UniversalCover X x₀`, `UniversalCover.simplyConnectedSpace` | Hatcher §1.3 (pp. 63–65, Prop. 1.36); Munkres Thm. 82.1 |
| `Classification.lean` | `PointedCovering`, `ConnectedCovering`, `PointedCovering.isIso_iff_subgroup_eq`, `ConnectedCovering.isIso_iff_conjugate`, `pointedClassificationEquiv`, `unpointedClassificationEquiv`, `universalCover_unique` | Hatcher Prop. 1.37, Thm. 1.38; Munkres Thms. 79.2, 79.4 |

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §1.3 (Prop. 1.36, Prop. 1.37, Thm. 1.38, Prop. 1.39).
- J. R. Munkres, *Topology* (2nd ed.), Prentice Hall (2000), §§79–82 (Thms. 79.2, 79.4, 81.2, 82.1).
