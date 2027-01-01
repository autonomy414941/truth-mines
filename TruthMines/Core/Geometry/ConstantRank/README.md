# Manifold Inverse Function, Submersion/Immersion, Constant-Rank, and Level Set Theorems

Pure-MIT, unconditional Lean 4 formalization of the differential-topological local-normal-form
theory of smooth maps between boundaryless manifolds — the Manifold Inverse Function Theorem,
derivative characterizations of submersions and immersions, the Constant-Rank and Global Rank
Theorems, the Smooth Implicit Function Theorem on product manifolds, and the Constant-Rank and
Regular Level Set (Embedded Submanifold) Theorems — following J. M. Lee, *Introduction to Smooth
Manifolds* (2nd ed., GTM 218, Springer, 2013, Chapters 4–5: Theorems 4.5, 4.12, 4.14, 5.12, and
Corollary 5.14) (`namespace TruthMines.Core.Geometry.ConstantRank`).

## Scope and Relationship to Mathlib and `TruthMines/Core/`

Mathlib v4.35.0 provides the Banach-space Inverse Function Theorem
(`HasStrictFDerivAt.toOpenPartialHomeomorph`, `ContDiffAt.to_localInverse`,
`ContDiffAt.toOpenPartialHomeomorph`, `HasStrictFDerivAt.localInverse_hasStrictFDerivAt`), the
basic definitions and API for local diffeomorphisms (`IsLocalDiffeomorphAt`, `IsLocalDiffeomorph`,
`IsLocalDiffeomorphAt.isInvertible_mfderiv`, `PartialDiffeomorph`), and the chart-level definitions
of submersions, immersions, differential immersions, and smooth embeddings
(`Manifold.IsSubmersionAt`, `Manifold.IsSubmersionAtOfComplement`, `Manifold.IsImmersionAt`,
`Manifold.IsImmersion`, `Manifold.IsDiffImmersionAt`, `Manifold.IsSmoothEmbedding`). However,
Mathlib v4.35.0 does not yet establish the manifold Inverse Function Theorem, the converse
derivative characterizations of submersions and immersions (explicitly noted as TODOs in
`Mathlib/Geometry/Manifold/Submersion.lean` and `Mathlib/Geometry/Manifold/ImmersionDiff.lean`),
the Constant-Rank or Global Rank Theorems, the manifold Implicit Function Theorem, or the
embedded submanifold structure on constant-rank and regular level sets.

This package builds directly on Mathlib's existing definitions (`IsLocalDiffeomorphAt`,
`Manifold.IsSubmersionAt`, `Manifold.IsSubmersionAtOfComplement`, `Manifold.IsImmersionAt`,
`Manifold.IsDiffImmersionAt`, `Manifold.IsSmoothEmbedding`, `Diffeomorph`, `ChartedSpace`,
`IsManifold`) without introducing duplicate wrapper types for those notions, and has zero overlap
with `TruthMines/Core/Geometry/Frobenius/` or `TruthMines/Core/Geometry/CommutingFlows/`:

- **Manifold Inverse Function Theorem** (`InverseFunction.lean`):
  lifts Mathlib's Banach-space Inverse Function Theorem to boundaryless `C^n` (`n ≠ 0`, `n : ℕ∞ω`)
  manifolds over any `RCLike` field `𝕜` (`ℝ` or `ℂ`) modeled on complete normed spaces, establishing
  the full equivalence `isLocalDiffeomorphAt_iff_isInvertible_mfderiv` (completing the converse of
  `IsLocalDiffeomorphAt.isInvertible_mfderiv`), the finite-dimensional bijectivity criterion
  (`isLocalDiffeomorphAt_of_bijective_mfderiv`, `isLocalDiffeomorph_iff_bijective_mfderiv`), and
  global diffeomorphism construction for bijections with invertible differential
  (`diffeomorphOfBijectiveOfIsInvertibleMFDeriv`).
- **Derivative Characterizations of Submersions & Immersions** (`SubmersionImmersion.lean`):
  directly completes Mathlib v4.35.0's TODOs for submersions and immersions on boundaryless `C^n`
  (`n ≠ 0`) manifolds over `RCLike 𝕜`:
  - Banach/split equivalence `isSubmersionAt_iff_hasRightInverse_mfderiv` (`IsSubmersionAt` iff
    eventually `C^n` and `mfderiv` admits a continuous right inverse) and finite-dimensional
    surjectivity equivalence `isSubmersionAt_iff_surjective_mfderiv` (plus
    `mfderiv_surjective_of_isSubmersionAt` and the canonical complement identification
    `submersionComplementEquivKer`).
  - Banach/split equivalence `isImmersionAt_iff_isDiffImmersionAt` (`IsImmersionAt` iff eventually
    `C^n` and `IsDiffImmersionAt`) and finite-dimensional injectivity equivalence
    `isImmersionAt_iff_injective_mfderiv` / `isImmersion_iff_injective_mfderiv`.
  - Local normal-form consequences: smooth local sections (`exists_localSection_of_isSubmersionAt`),
    open-map property (`isOpenMap_of_forall_isSubmersionAt`, `isOpenMap_of_isSubmersion`), local
    topological embedding for immersions (`exists_isEmbedding_nhds_of_isImmersionAt`), composition
    closures (`isSubmersionAt_comp`, `isImmersionAt_comp`), and local-diffeomorphism / diffeomorphism
    specializations.
- **Constant-Rank Theorem & Global Rank Theorem** (`ConstantRank.lean`):
  proves the **Rank Theorem (Lee, Thm. 4.12)** (`rank_theorem`, `constantRankCharts`,
  `constantRankCharts_of_contMDiff`) for `C^n` (`n ≠ 0`) maps between finite-dimensional
  boundaryless manifolds over `ℝ` or `ℂ` whose differential has locally constant rank `r`: constructs
  charts `domChart` around `x` and `codChart` around `f x` with model splittings
  `E ≃L[𝕜] (U × V)` and `E'' ≃L[𝕜] (U × W)` (`finrank 𝕜 U = r`) in which `f` has canonical
  projection-inclusion form `(u, v) ↦ (u, 0)` (`ConstantRankCharts.writtenInCharts`,
  `ConstantRankCharts.apply_eq`, `ConstantRankCharts.eq_iff_fst_eq`). Deduces all three parts of
  the **Global Rank Theorem (Lee, Thm. 4.14)**:
  - injective constant-rank map ⇒ smooth immersion (`isImmersion_of_injective_of_constantRank`),
  - surjective constant-rank map from a second-countable manifold to a `T2` manifold ⇒ smooth
    submersion via the Baire Category Theorem (`isSubmersionAt_of_surjective_of_constantRank`,
    `isSubmersionAtOfComplement_of_surjective_of_constantRank`),
  - bijective constant-rank map ⇒ global `C^n` diffeomorphism
    (`diffeomorphOfBijectiveOfConstantRank`, `diffeomorphOfBijectiveOfConstantRankOfEqualDim`).
- **Smooth Implicit Function Theorem & Constant-Rank / Regular Level Set Theorems** (`LevelSet.lean`):
  proves the **Smooth Implicit Function Theorem on Product Manifolds** (`exists_implicit_contMDiffOn`
  on Banach manifolds with explicit implicit derivative formula, and
  `exists_implicit_contMDiffOn_of_bijective` on finite-dimensional manifolds). From
  `ConstantRankCharts`, constructs the canonical slice-chart `ChartedSpace` and `IsManifold`
  structure of dimension `finrank 𝕜 E - r` on any constant-rank fiber `↥(f ⁻¹' {y})`
  (`constantRankLevelSetSliceChart`, `constantRankLevelSetChartedSpace`,
  `constantRankLevelSet_isManifold`), proves that `Subtype.val : ↥(f ⁻¹' {y}) → M` is a `C^n`
  smooth embedding (`constantRankLevelSet_isSmoothEmbedding`) whose tangent image at every `x`
  equals `LinearMap.ker (mfderiv I J f x.1)` (`constantRankLevelSet_range_mfderiv_val`), and
  packages the **Constant-Rank Level Set Theorem (Lee, Thm. 5.12)** (`constantRank_levelSet_theorem`, `constantRank_levelSet_isClosedEmbedding`)
  and **Regular Level Set Theorem (Lee, Cor. 5.14)** (`IsRegularValue`, `regular_levelSet_theorem`,
  `regular_levelSet_isClosedEmbedding`).

## Modules and Main Theorems

| Module | Headline Theorems & Definitions | Reference |
|---|---|---|
| `InverseFunction.lean` | `exists_openPartialHomeomorph_contDiffOn`, `isLocalDiffeomorphAt_of_isInvertible_mfderiv`, `isLocalDiffeomorphAt_iff_isInvertible_mfderiv`, `isLocalDiffeomorph_iff_isInvertible_mfderiv`, `isLocalDiffeomorphAt_of_bijective_mfderiv`, `isLocalDiffeomorph_iff_bijective_mfderiv`, `diffeomorphOfBijectiveOfIsInvertibleMFDeriv` | Lee GTM 218, Ch. 4, Thm. 4.5 (Manifold Inverse Function Theorem) |
| `SubmersionImmersion.lean` | `hasRightInverse_mfderiv_of_isSubmersionAt`, `mfderiv_surjective_of_isSubmersionAt`, `isSubmersionAt_of_hasRightInverse_mfderiv`, `isSubmersionAt_iff_hasRightInverse_mfderiv`, `isSubmersionAt_iff_surjective_mfderiv`, `exists_localSection_of_isSubmersionAt`, `isOpenMap_of_forall_isSubmersionAt`, `isImmersionAt_of_isDiffImmersionAt`, `isImmersionAt_iff_isDiffImmersionAt`, `isImmersionAt_iff_injective_mfderiv`, `exists_isEmbedding_nhds_of_isImmersionAt`, `isImmersion_iff_injective_mfderiv` | Lee GTM 218, Ch. 4 (Submersions, Immersions & Local Normal Forms); Mathlib v4.35.0 TODOs |
| `ConstantRank.lean` | `LinearRankSplit`, `linearRankSplit`, `ConstantRankCharts`, `rank_theorem`, `constantRankCharts`, `constantRankCharts_of_contMDiff`, `ConstantRankCharts.apply_eq`, `ConstantRankCharts.eq_iff_fst_eq`, `isImmersion_of_injective_of_constantRank`, `isSubmersionAt_of_surjective_of_constantRank`, `isSubmersionAtOfComplement_of_surjective_of_constantRank`, `diffeomorphOfBijectiveOfConstantRank`, `diffeomorphOfBijectiveOfConstantRankOfEqualDim` | Lee GTM 218, Ch. 4, Thms. 4.12 & 4.14 (Rank Theorem & Global Rank Theorem) |
| `LevelSet.lean` | `exists_implicit_contMDiffOn`, `exists_implicit_contMDiffOn_of_bijective`, `constantRankLevelSetSliceChart`, `constantRankLevelSetChartedSpace`, `constantRankLevelSet_isManifold`, `constantRankLevelSet_isSmoothEmbedding`, `constantRankLevelSet_range_mfderiv_val`, `constantRank_levelSet_theorem`, `constantRank_levelSet_isClosedEmbedding`, `IsRegularValue`, `regular_levelSet_theorem`, `regular_levelSet_isClosedEmbedding` | Lee GTM 218, Ch. 5, Thm. 5.12 & Cor. 5.14 (Implicit Function, Constant-Rank & Regular Level Set Theorems) |

## References

- J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Graduate Texts in Mathematics 218,
  Springer, New York, 2013, Chapters 4–5 (Theorems 4.5, 4.12, 4.14, 5.12, and Corollary 5.14).
