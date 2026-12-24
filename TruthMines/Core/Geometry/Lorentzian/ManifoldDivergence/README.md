# Global Riemannian and Lorentzian manifold divergence and boundary-flux theorem

This package formalizes classical foundation infrastructure for the approved
`lorentzian-einstein-pde` track (target 6 in
[`TruthMines/Core/FOUNDATIONS.md`](../../../FOUNDATIONS.md)). It claims no new
open-problem result.

## Integration

The modules live under `TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence`
and build directly on existing repository and Mathlib foundations without
parallel metric proxies or re-implemented partitions of unity:

* `TruthMines.Core.Geometry.Lorentzian.Basic` (`PseudoRiemannianMetric`,
  `LorentzianMetric`), `ChartIndex` (`ChartMetricGram.gram`,
  `ChartMetricGram.gram_unit`, `ChartMetricGram.raise_components`), `LeviCivitaChart` (`Compatible`, `koszul`),
  `ChartFrame` (`constVector_bracket`), `ConnectionCoefficients` (`differentiate_coefficients`),
  `NullOptics.Expansion` (`expansion`), `TruthMines.Core.Analysis.CompactTests`
  (`IsC1TestOn`), and `TruthMines.Core.LinearAlgebra.Determinant.Jacobi`
  (derivation counterpart of `hasFDerivWithinAt_det`).
* Mathlib's `ModelWithCorners` (including the half-space model `𝓡∂ (m + 1)` and
  boundaryless model `𝓘(ℝ, EuclideanSpace ℝ (Fin n))`),
  `ModelWithCorners.extendCoordChange` (`extendCoordChange_source_mem_nhdsWithin`,
  `isInvertible_fderivWithin_extendCoordChange`,
  `ModelWithCorners.contDiffWithinAt_extendCoordChange`),
  `isInvertible_mfderiv_extend`, `IsLocalDiffeomorphAt.isBoundaryPoint_iff`,
  `PartialDiffeomorph.isLocalDiffeomorphAt`, `contMDiffOn_of_mem_maximalAtlas`,
  `contMDiffOn_symm_of_mem_maximalAtlas`,
  `frontier_range_modelWithCornersEuclideanHalfSpace`,
  `LinearMap.BilinForm.toMatrix_comp`,
  `LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec`,
  `ContinuousLinearMap.toBilinForm`, `Matrix.IsSymm.dotProduct_mulVec_comm`,
  `fderiv_of_notMem_tsupport`, `tsupport_comp_subset`,
  `tsupport_smul_subset_left`, `notMem_tsupport_iff_eventuallyEq`,
  `PiLp.toLp_single`, `PiLp.coe_symm_continuousLinearEquiv`,
  `Set.EqOn.of_subset_closure`, `Dense.open_subset_closure_inter`,
  `IsCompact.exists_bound_of_continuousOn`, `compl_mem_ae_iff`,
  `mem_posTangentConeAt_of_segment_subset`,
  `IsLocalMinOn.hasFDerivWithinAt_nonneg`,
  `IsLocalMinOn.hasFDerivWithinAt_eq_zero`,
  `SmoothPartitionOfUnity`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`,
  `MeasureTheory.IntegrableOn.of_forall_sdiff_eq_zero`,
  `ContinuousOn.measurable_piecewise`, `Continuous.matrix_det`,
  `LinearEquiv.isUnit_det'`, `WithLp.ofLp_sum`, `Convex.addHaar_frontier` /
  `ModelWithCorners.convex_range`, `range_mem_nhds_isInteriorPoint`,
  `ModelWithCorners.interior_eq_univ`, `BoundarylessManifold.isInteriorPoint`,
  `ModelWithCorners.uniqueDiffOn_preimage`, `ContDiffOn.abs` /
  `ContDiffOn.sqrt`, `HasFDerivWithinAt.abs_of_neg` / `abs_of_pos`,
  `TangentBundle.symmL_trivializationAt` /
  `TangentBundle.symmL_trivializationAt_eq_core` / `hom_trivializationAt_apply`,
  `SmoothBumpFunction.nhds_basis_tsupport`, `ContMDiff.continuous_tangentMap`,
  `extChartAt_target_subset_closure_interior`, `continuousAt_extChartAt_symm`,
  `ModelWithCorners.isInteriorPoint_iff_of_mem_atlas`,
  `OpenPartialHomeomorph.interior_extend_target_subset_interior_range`,
  `fderivWithin_extChartAt_comp_extChartAt_symm_range`,
  `modelWithCornersEuclideanHalfSpace_symm_apply_of_le`,
  `ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin`,
  `ContMDiffAt.contMDiffAt_tangentMap`, `ContMDiffWithinAt.clm_bundle_apply₂`,
  `contMDiff_snd_tangentBundle_modelSpace`, `nhdsWithin_extend_target_eq`,
  `isOpen_extend_target`, `continuousAt_extend_symm'`,
  `Filter.EventuallyEq.fderivWithin_eq_of_mem`, `Set.projIcc` /
  `continuous_projIcc`, and the Jacobian change-of-variables formula.

## Module layout

* [Algebra.lean](Algebra.lean): Jacobi's formula for `det` and
  `√|det G|` (`hasFDerivWithinAt_det`, `hasFDerivWithinAt_sqrt_abs_det`),
  `det_blockLowerTriangular`, `outwardSign` (with `outwardSign_eq_one_of_posDef`),
  and half-space boundary embedding/projection (`halfSpaceEmbedding`,
  `halfSpaceProj`).
* [LocalDivergence.lean](LocalDivergence.lean): compactly supported
  `C¹` divergence theorems on `ℝⁿ`
  (`integral_divergence_eq_zero_of_hasCompactSupport`, via
  `TruthMines.Core.Analysis.IsC1TestOn`) and on the closed half-space
  `EuclideanHalfSpace (m + 1)`
  (`integral_halfSpace_divergence_of_hasCompactSupport`, derived from Mathlib's
  `MeasureTheory.Integral.DivergenceTheorem`).
* [ChartGeometry.lean](ChartGeometry.lean): chart transition helpers built directly
  on Mathlib's `ModelWithCorners.extendCoordChange`, `chartGram` (matched to
  `ChartMetricGram.gram` via `chartGram_eq_gram`), `chartVolumeDensity` (`√|det g|`)
  with change-of-variables transformation law, `chartVecCoord`, and `chartDivergence`.
* [BoundaryGeometry.lean](BoundaryGeometry.lean):
  `HasNonNullBoundary`, `IsRiemannian`, induced `boundaryGram` and
  `boundaryVolumeDensity`, `outwardUnitNormal`, `boundarySign` (`g(ν, ν) ∈ {±1}`,
  equal to `1` via `boundarySign_eq_one_of_isRiemannian`), boundary transition
  invariance, the full transverse coordinate law
  `chartCoordEquiv_normal_transform`, and `boundary_flux_chart_identity`.
* [Measures.lean](Measures.lean): intrinsic
  `metricVolumeMeasure` and `boundaryMeasure` assembled via
  `SmoothPartitionOfUnity` (with partition-independence theorems
  `metricVolumeMeasureFrom_eq`, `boundaryMeasureFrom_eq`, and
  `boundaryMeasure_eq_of_partition`), `isFiniteMeasure_metricVolumeMeasure`,
  `boundaryMeasure_integral_eq_sum_chartIntegral_on_boundary`, and
  chart-independent `metricDivergence` agreeing with `chartDivergence` in every
  maximal-atlas chart (`metricDivergence_eq_chartDivergence`).
* [BoundaryFluxDensity.lean](BoundaryFluxDensity.lean): the actual directed
  outward density `chartBoundaryFluxDensity`, its boundary Jacobian
  transformation, its tangential kernel, genuinely integrable partition
  summands, and the boundary-local integral `boundaryFluxIntegral` assembled
  from `boundaryFluxIntegralFrom` without using the volume divergence.
* [GlobalTheorem.lean](GlobalTheorem.lean): single-chart and
  global divergence theorems (`chart_divergence_integral_eq_zero_boundaryless`,
  `boundaryless_divergence_eq_zero`,
  `chart_divergence_integral_eq_boundary_density`, `global_divergence_theorem_density`,
  `boundaryFluxIntegral_eq_of_partition`, `boundaryFluxIntegral_eq_nonNull`,
  `chart_divergence_integral_eq_boundary_flux`, `global_divergence_theorem`,
  `riemannian_divergence_theorem`, `lorentzian_divergence_theorem`,
  `global_divergence_eq_zero_of_boundary_empty`),
  `metricVolumeMeasure_boundary_eq_zero`, the Levi-Civita bridge
  (`NullOptics.expansion`, `ConnectionCoefficients.differentiate_coefficients`, `metricDivergence_eq_covDivergence`,
  `global_divergence_theorem_density_of_leviCivita`,
  `global_divergence_theorem_of_leviCivita`,
  `boundaryless_divergence_eq_zero_of_leviCivita`), and non-vacuity witnesses on
  `Set.Icc (0 : ℝ) 1` (`riemannian_divergence_witness_Icc` with `g = dx²`,
  `boundarySign = 1`, integral `= 1`, and `lorentzian_divergence_witness_Icc`
  with `g = -dt²`, `boundarySign = -1`, integral `= 1`).
* [NullBoundaryWitness.lean](NullBoundaryWitness.lean): constructs an actual
  flat Lorentzian two-dimensional half-space with metric `du dv + dv du`.
  At its boundary the induced Gram determinant vanishes, yet the smooth
  transverse coordinate field has directed outward flux density `-1`
  (`null_boundary_flux_witness_halfSpace`). This is a local model witness,
  not a compact-manifold example.

## Headline theorems

* `global_divergence_theorem_density`: on every compact Hausdorff smooth
  manifold with boundary (`𝓡∂ (m + 1)`), every smooth pseudo-Riemannian metric
  `g` and `C¹` tangent field `X` satisfy
  $$\int_M \operatorname{div}_g(X)\, dV_g = \int_{\partial M} \mathcal{F}_g(X).$$
  The signed density `𝓕_g(X)` is defined in actual half-space charts by
  `-X⁰ √|det g|`, using the full ambient metric determinant. Boundary
  transitions have positive transverse derivative and their boundary
  Jacobian transforms this density with its absolute determinant. The
  integral is assembled directly from these chart densities, and
  `boundaryFluxIntegral_eq_of_partition` proves that any subordinate finite
  smooth partition yields the same integral for `C¹` fields. Every such
  summand is genuinely integrable (`boundaryFluxIntegralFrom_integrable_summands`),
  and changing a field only away from the boundary does not change its flux
  (`boundaryFluxIntegral_congr_on_boundary`).
  `global_divergence_theorem_density_of_leviCivita` gives the actual
  covariant-divergence version. No induced boundary determinant or unit
  normal occurs in these theorems, so null and mixed-signature boundaries
  are included. `boundaryFluxIntegral_eq_nonNull` recovers the original
  unit-normal formula exactly.
* `global_divergence_theorem`: on a compact Hausdorff smooth manifold with
  boundary (`𝓡∂ (m + 1)`) equipped with a smooth pseudo-Riemannian metric `g`
  satisfying `HasNonNullBoundary g` and a `C¹` tangent field `X`,
  $$\int_M \operatorname{div}_g(X)\, dV_g = \int_{\partial M} \varepsilon\, g(X, \nu)\, dS_g,$$
  where `ε = boundarySign g` and `ν = outwardUnitNormal g`.
* `riemannian_divergence_theorem`: positive-definite specialization with `ε = 1`.
* `lorentzian_divergence_theorem`: `LorentzianMetric` specialization with
  `ε ∈ {±1}` for non-null (spacelike or timelike) boundaries.
* `global_divergence_eq_zero_of_boundary_empty` and
  `boundaryless_divergence_eq_zero`: closed-manifold vanishing corollaries.
* `metricDivergence_eq_covDivergence`,
  `global_divergence_theorem_of_leviCivita`, and
  `boundaryless_divergence_eq_zero_of_leviCivita`: identification of
  `metricDivergence` with the trace `NullOptics.expansion` of any compatible
  torsion-free Mathlib `CovariantDerivative` at interior points (under
  `hadm : AdmissibleModel I M`), lifting the global theorems to `NullOptics.expansion`.

## References and sign conventions

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed. (Springer, 2012,
  GTM 218), Theorem 16.32 (divergence theorem on oriented Riemannian manifolds
  with boundary; see also *Introduction to Riemannian Manifolds*, 2nd ed.,
  Springer, 2018, GTM 176, Problem 2-22). Here the volume and boundary measures
  are built from coordinate densities `√|det g|` and `√|det g∂|` via smooth
  partitions of unity, so no global orientation is required.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*
  (Academic Press, 1983), Chapters 3 and 7 (semi-Riemannian metrics, covariant
  differentiation, and volume constructions with metric signature).
* R. M. Wald, *General Relativity* (University of Chicago Press, 1984),
  Appendix B.2 (integration, Stokes's theorem, and Gauss's theorem in curved
  spacetime, expressing `∇ₐ vᵃ = |g|⁻¹/² ∂ₐ(|g|¹/² vᵃ)` and relating the
  volume integral to the boundary flux with induced density and unit normal).
* E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics*
  (Cambridge University Press, 2004), [§3.2 Eq. (3.15) and §3.3 Eq. (3.22)](https://strangebeautiful.com/other-texts/poisson-rel-toolkit.pdf#page=85)
  (directed surface element and Gauss theorem, including null hypersurfaces;
  the unit-normal sign-factor expression is its non-null specialization).

`HasNonNullBoundary g` states that the induced boundary Gram matrix `g∂` is
nondegenerate at every boundary point (equivalently `(g⁻¹)₀₀ ≠ 0` in half-space
charts). Under this hypothesis, `outwardUnitNormal g` is the unique outward
unit normal `ν` orthogonal to `T(∂M)` satisfying `|g(ν, ν)| = 1`, and
`boundarySign g x = g(ν, ν) ∈ {±1}` equals `outwardSign` of the chart Gram
matrix:

* For Riemannian metrics (`IsRiemannian g`), `g(ν, ν) = 1`, so `ε = 1` and the
  boundary integrand reduces to `g(X, ν)`.
* For Lorentzian metrics in mostly-plus signature `(-, +, …, +)`, `ε = 1` on a
  timelike boundary (spacelike outward normal) and `ε = -1` on a spacelike
  boundary (timelike outward normal). Multiplying the boundary pairing by `ε`
  unifies both cases: in `lorentzian_divergence_witness_Icc` (`M = [0, 1]`,
  `g = -dt²`, `X = t ∂_t`), the boundary is spacelike with `ε = -1` and the
  signed outward flux equals `(-1) · (-1) = 1`, matching `∫₀¹ div_g(X) dV_g = 1`.

## Scope and assumptions

* Manifolds are compact Hausdorff `C∞` manifolds modeled on
  `EuclideanHalfSpace (m + 1)` (with boundary) or `EuclideanSpace ℝ (Fin n)`
  (boundaryless), and vector fields are `C¹`.
* The directed-density theorem requires no `HasNonNullBoundary` hypothesis.
  The induced boundary metric may be degenerate, including at every
  boundary point. Only the older unit-normal specialization assumes
  `HasNonNullBoundary g`. Manifolds with corners of codimension `≥ 2` and
  nonsmooth boundaries are out of scope.
* `AtlasConnection.existsCompatibleTorsionFree` (`MetricConnection.lean`)
  currently proves existence of a compatible torsion-free connection for
  boundaryless models `𝓘(ℝ, E)`, so `metricDivergence_eq_covDivergence` and
  `global_divergence_theorem_of_leviCivita` quantify over any compatible
  torsion-free `CovariantDerivative`.
* The mathematical proofs use zero `sorry`, zero `native_decide`, and only
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
