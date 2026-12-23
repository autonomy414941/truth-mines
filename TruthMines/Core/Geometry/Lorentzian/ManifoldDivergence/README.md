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
  `ChartMetricGram.gram_unit`), `LeviCivitaChart` (`Compatible`, `koszul`), and
  `ChartFrame` (`constVector_bracket`).
* Mathlib's `ModelWithCorners` (including the half-space model `𝓡∂ (m + 1)` and
  boundaryless model `𝓘(ℝ, EuclideanSpace ℝ (Fin n))`),
  `SmoothPartitionOfUnity`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`,
  and the Jacobian change-of-variables formula.

## Module layout

* [Algebra.lean](Algebra.lean) (441 lines): Jacobi's formula for `det` and
  `√|det G|` (`hasFDerivWithinAt_det`, `hasFDerivWithinAt_sqrt_abs_det`),
  `det_blockLowerTriangular`, `outwardSign` (with `outwardSign_eq_one_of_posDef`),
  half-space boundary embedding/projection (`halfSpaceEmbedding`,
  `halfSpaceProj`), and `volume_hyperplane_zero_eq_zero`.
* [LocalDivergence.lean](LocalDivergence.lean) (395 lines): compactly supported
  `C¹` divergence theorems on `ℝⁿ`
  (`integral_divergence_eq_zero_of_hasCompactSupport`) and on the closed
  half-space `EuclideanHalfSpace (m + 1)`
  (`integral_halfSpace_divergence_of_hasCompactSupport`), derived from Mathlib's
  `MeasureTheory.Integral.DivergenceTheorem`.
* [ChartGeometry.lean](ChartGeometry.lean) (888 lines): chart overlaps and
  transitions, `chartGram` (matched to `ChartMetricGram.gram` via
  `chartGram_eq_gram`), `chartVolumeDensity` (`√|det g|`) with change-of-variables
  transformation law, `chartVecCoord`, and `chartDivergence`.
* [BoundaryGeometry.lean](BoundaryGeometry.lean) (1,067 lines):
  `HasNonNullBoundary`, `IsRiemannian`, induced `boundaryGram` and
  `boundaryVolumeDensity`, `outwardUnitNormal`, `boundarySign` (`g(ν, ν) ∈ {±1}`,
  equal to `1` via `boundarySign_eq_one_of_isRiemannian`), boundary transition
  invariance, and `boundary_flux_chart_identity`.
* [Measures.lean](Measures.lean) (1,821 lines): intrinsic
  `metricVolumeMeasure` and `boundaryMeasure` assembled via
  `SmoothPartitionOfUnity` (with partition-independence theorems such as
  `boundaryMeasure_eq_of_partition`), finiteness
  (`isFiniteMeasure_metricVolumeMeasure`, `isFiniteMeasure_boundaryMeasure`),
  strict positivity (`metricVolumeMeasure_univ_pos`), and chart-independent
  `metricDivergence` agreeing with `chartDivergence` in every maximal-atlas
  chart (`metricDivergence_eq_chartDivergence`).
* [GlobalTheorem.lean](GlobalTheorem.lean) (2,055 lines): single-chart and
  global divergence theorems (`chart_divergence_integral_eq_zero_boundaryless`,
  `boundaryless_divergence_eq_zero`,
  `chart_divergence_integral_eq_boundary_flux`, `global_divergence_theorem`,
  `riemannian_divergence_theorem`, `lorentzian_divergence_theorem`,
  `global_divergence_eq_zero_of_boundary_empty`),
  `metricVolumeMeasure_boundary_eq_zero`, the Levi-Civita bridge
  (`covDivergence`, `metricDivergence_eq_covDivergence`,
  `global_divergence_theorem_of_leviCivita`,
  `boundaryless_divergence_eq_zero_of_leviCivita`), and non-vacuity witnesses on
  `Set.Icc (0 : ℝ) 1` (`riemannian_divergence_witness_Icc` with `g = dx²`,
  `boundarySign = 1`, integral `= 1`, and `lorentzian_divergence_witness_Icc`
  with `g = -dt²`, `boundarySign = -1`, integral `= 1`).

## Headline theorems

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
  `metricDivergence` with the trace `covDivergence` of any compatible
  torsion-free Mathlib `CovariantDerivative` at interior points, lifting the
  global theorems to `covDivergence`.

## Scope and assumptions

* Manifolds are compact Hausdorff `C∞` manifolds modeled on
  `EuclideanHalfSpace (m + 1)` (with boundary) or `EuclideanSpace ℝ (Fin n)`
  (boundaryless), and vector fields are `C¹`.
* The boundary-flux theorems assume `HasNonNullBoundary g` so the induced
  boundary volume density and unit outward normal are well defined; null
  boundaries and manifolds with corners of codimension `≥ 2` are out of scope.
* All six Lean modules build with zero `sorry`, zero `native_decide`, zero
  warnings, and depend only on standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
