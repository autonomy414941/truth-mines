# Frobenius Integrability Theorem for Involutive Smooth Distributions

Pure-MIT, unconditional Lean 4 formalization of the Frobenius integrability theorem, flat
coordinate charts, local integral manifolds, and local slice uniqueness for smooth rank-`k`
distributions on real Banach spaces and boundaryless smooth manifolds, following J. M. Lee,
*Introduction to Smooth Manifolds* (2nd ed., GTM 218, Springer, 2013, Chapter 19: Theorem 19.12
and Proposition 19.16) (`namespace TruthMines.Core.Geometry.Frobenius`).

## Scope and Relationship to Mathlib and `TruthMines/Core/`

Mathlib v4.35.0 provides vector-field pullbacks and Lie brackets on Banach spaces and smooth
manifolds (`VectorField.lieBracket`, `VectorField.pullback`, `VectorField.mlieBracket`,
`VectorField.mpullback`), subspaces (`Submodule.span`), open partial homeomorphisms
(`OpenPartialHomeomorph`), Hahn–Banach extension (`exists_extension_norm_eq`), and nonsingular matrix inversion
(`Matrix.nonsing_inv_mul`, `Matrix.mul_nonsing_inv`). Existing pure-MIT `TruthMines/Core/` modules
provide smooth matrix determinants and pointwise inverses
(`TruthMines.Core.Analysis.MatrixSmoothness.Basic`: `contDiffAt_det`, `contDiffAt_inv_entry`),
simultaneous local rectification and Hahn–Banach dual frames
(`TruthMines.Core.Geometry.CommutingFlows.SimultaneousRectification`: `exists_dual_family`,
`exists_simultaneous_rectification`, `exists_simultaneous_rectification_manifold`), and
chart-differential inversion
(`TruthMines.Core.Geometry.CommutingFlows.FlowLieDerivative.extChartAt_mfderiv_inv`).

This package represents rank-`k` distributions directly as families of subspaces
`D : E → Submodule ℝ E` (Banach spaces) and `D : (x : M) → Submodule ℝ (TangentSpace I x)`
(smooth manifolds), introducing no wrapper structures, and supplies the missing Chapter 19
Frobenius theory:

- **Smooth distributions, frames, involutivity, and flat charts** (`Distribution.lean`):
  faithful general-purpose predicates `IsSmoothLocalFrameOn`, `IsSmoothDistributionOn`,
  `IsInvolutiveOn`, `IsFlatChartOn`, `IsCompletelyIntegrableOn`, `IsLocalIntegralManifoldOn`,
  and `IsIntegrableOn` together with their manifold counterparts (`*OnManifold` and global
  `IsSmoothDistribution`, `IsInvolutive`, `IsCompletelyIntegrable`, `IsIntegrable`). Establishes
  smooth local coefficient extraction (`exists_smooth_coeffs_of_frame`, reusing
  `CommutingFlows.exists_dual_family` and `Analysis.MatrixSmoothness`), the frame criterion for involutivity
  (`isInvolutiveOn_iff_frame_lieBracket`, `isInvolutiveOnManifold_iff_frame_mlieBracket`), and the
  converse that every flat chart / completely integrable distribution is smooth and involutive
  (`IsFlatChartOn.isInvolutiveOn`, `IsCompletelyIntegrableOn.isInvolutiveOn`,
  `IsFlatChartOnManifold.isInvolutiveOnManifold`, `IsCompletelyIntegrable.isInvolutive`).
- **Commuting-frame projection and Frobenius local flat-chart theorem** (`FrobeniusTheorem.lean`):
  projects any smooth rank-`k` involutive local frame onto a Hahn–Banach coordinate splitting so its
  first `k` components form the identity matrix and proves pairwise commutativity `[W_i, W_j] = 0`
  from involutivity (`exists_commuting_frame_of_involutive`,
  `exists_commuting_frame_manifold_of_involutive`). Applies
  `TruthMines.Core.Geometry.CommutingFlows.exists_simultaneous_rectification` and
  `exists_simultaneous_rectification_manifold` to construct local `C^∞` flat charts centered at any
  point on Banach spaces (`exists_flat_chart_of_involutive`, `frobenius_theorem_banach`),
  finite-dimensional spaces (`exists_flat_chart_of_involutive_of_finrank`,
  `exists_flat_chart_of_involutive_fin`), and boundaryless smooth manifolds
  (`exists_flat_chart_manifold_of_involutive`, `frobenius_theorem_manifold_on`,
  `frobenius_theorem_manifold`).
- **Local integral manifolds, 3-way Frobenius equivalence, and slice uniqueness**
  (`IntegralManifold.lean`): proves that constant-transverse slices `t ↦ φ.symm (t, c)` of any flat
  chart are local `k`-dimensional integral manifolds (`IsFlatChartOn.isLocalIntegralManifoldOn_slice`,
  `IsFlatChartOnManifold.isLocalIntegralManifoldOnManifold_slice`), proves the converse
  `IsIntegrableOn → IsInvolutiveOn` (`IsIntegrableOn.isInvolutiveOn`,
  `IsIntegrableOnManifold.isInvolutiveOnManifold`, `IsIntegrable.isInvolutive`), packages the full
  3-way equivalence (involutive ⇔ completely integrable ⇔ integrable) of Lee, Thm. 19.12
  (`frobenius_theorem_tfae_banach`, `frobenius_theorem_tfae_manifold_on`,
  `frobenius_theorem_tfae_manifold`), provides local integral manifold existence
  (`exists_local_integral_manifold_banach`, `exists_local_integral_manifold_manifold`), and proves
  constancy of transverse coordinates and local single-slice containment for connected tangent curves
  and connected differentiable (`DifferentiableAt` / `MDifferentiableAt`) maps and integral manifolds
  lying inside a flat chart (connected in-chart part of Lee, Prop. 19.16; the countable decomposition
  of `H ∩ U` into relatively open embedded pieces is not formalized:
  `flatChart_snd_const_of_tangent_curve_banach`, `flatChart_snd_const_of_tangent_map_banach`,
  `integral_manifold_subset_slice_banach`, `flatChart_snd_const_of_tangent_curve_manifold`,
  `flatChart_snd_const_of_tangent_map_manifold`, `integral_manifold_subset_slice_manifold`).

## Modules and Main Theorems

| Module | Headline Theorems | Reference |
|---|---|---|
| `Distribution.lean` | `exists_smooth_coeffs_of_frame`, `isInvolutiveOn_iff_frame_lieBracket`, `IsFlatChartOn.mem_iff_fderiv_snd_eq_zero`, `IsFlatChartOn.isInvolutiveOn`, `IsCompletelyIntegrableOn.isInvolutiveOn`, `isInvolutiveOnManifold_iff_frame_mlieBracket`, `IsFlatChartOnManifold.mem_iff_mfderiv_snd_eq_zero`, `IsFlatChartOnManifold.isInvolutiveOnManifold`, `IsCompletelyIntegrable.isInvolutive` | Lee GTM 218, Ch. 19 (distributions, frames, flat charts & converse) |
| `FrobeniusTheorem.lean` | `exists_commuting_frame_of_involutive`, `exists_flat_chart_of_involutive`, `frobenius_theorem_banach`, `exists_flat_chart_of_involutive_of_finrank`, `exists_flat_chart_of_involutive_fin`, `exists_commuting_frame_manifold_of_involutive`, `exists_flat_chart_manifold_of_involutive`, `frobenius_theorem_manifold_on`, `frobenius_theorem_manifold` | Lee GTM 218, Ch. 19, Thm. 19.12 (Frobenius flat-chart theorem) |
| `IntegralManifold.lean` | `IsFlatChartOn.isLocalIntegralManifoldOn_slice`, `IsIntegrableOn.isInvolutiveOn`, `frobenius_theorem_tfae_banach`, `exists_local_integral_manifold_banach`, `flatChart_snd_const_of_tangent_curve_banach`, `flatChart_snd_const_of_tangent_map_banach`, `integral_manifold_subset_slice_banach`, `IsFlatChartOnManifold.isLocalIntegralManifoldOnManifold_slice`, `IsIntegrable.isInvolutive`, `frobenius_theorem_tfae_manifold_on`, `frobenius_theorem_tfae_manifold`, `exists_local_integral_manifold_manifold`, `flatChart_snd_const_of_tangent_curve_manifold`, `flatChart_snd_const_of_tangent_map_manifold`, `integral_manifold_subset_slice_manifold` | Lee GTM 218, Ch. 19, Thm. 19.12 & Prop. 19.16 |

## References

- J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Graduate Texts in Mathematics 218,
  Springer (2013), Chapter 19: Distributions and Foliations (Theorem 19.12 and Proposition 19.16).
