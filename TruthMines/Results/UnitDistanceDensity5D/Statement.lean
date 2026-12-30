module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 5D Unit-Distance-Avoiding Density, Chromatic Number, and Bessel Barrier

Defines the 5D specialization (`Space5`, `IsUnitDistanceAvoiding`, `unitDistanceSupremeDensity`),
the 5D spherical profile `omega5`, the unique first positive zero `besselRoot5D ∈ (3π/2, 2π)` of
`Ω₇`, the closed-form Bessel-extremal bound `besselDualOpt`, the extremal correlation kernel
`dualCorrKernel`, and quadratic configuration cuts `AvoidingCut5D`, together with the four settled
headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity5D

open MeasureTheory TruthMines.Core.Geometry.EuclideanPeriodization

/-- Five-dimensional Euclidean space `ℝ⁵` equipped with the `L²` norm. -/
abbrev Space5 : Type := Space 5

/-- A subset `A ⊆ ℝ⁵` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space5) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- The supreme centered-cube upper density `m₁(ℝ⁵)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁵`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 5

noncomputable section

/-- Five-dimensional spherical Fourier profile `Ω₅(x) = 3 (sin x - x cos x) / x³` (`Ω₅(0) = 1`). -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3 * (Real.sin x - x * Real.cos x) / x ^ 3

/-- Numerator `(3 - t²) sin t - 3 t cos t` of `Ω₇(t) = 15 * g7Num t / t⁵`. -/
def g7Num (t : ℝ) : ℝ :=
  (3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t

theorem exists_g7Num_root :
    ∃ y ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), g7Num y = 0 := by
  have hle : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous g7Num := by unfold g7Num; fun_prop
  have hpos : 0 < g7Num (3 * Real.pi / 2) := by
    unfold g7Num
    have hs : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    have hc : Real.cos (3 * Real.pi / 2) = 0 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hs, hc]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hneg : g7Num (2 * Real.pi) < 0 := by
    unfold g7Num
    rw [Real.sin_two_pi, Real.cos_two_pi]
    linarith [Real.pi_gt_three]
  exact intermediate_value_Icc' hle hcont.continuousOn ⟨hneg.le, hpos.le⟩

/-- The unique first positive root `y₀ ∈ (3π/2, 2π)` of `Ω₇(y₀) = 0` (`J_{5/2}(y₀) = 0`),
approximately `5.76345919689455`. -/
def besselRoot5D : ℝ :=
  Classical.choose exists_g7Num_root

/-- Common denominator `y₀² - 3 + (y₀² + 3) cos y₀ > 0` of the closed-form 5D dual weights. -/
def besselDualDen : ℝ :=
  besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D

/-- The exact closed-form Bessel-extremal upper bound `B₅* = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀)`
for the radial-derivative spectral dual in `ℝ⁵` (`≈ 0.0422344850146194`). -/
def besselDualOpt : ℝ :=
  3 * Real.cos besselRoot5D / besselDualDen

/-- Zero-frequency dual weight `w₀ = B₅* = 3 cos y₀ / D`. -/
def dualWeightZero : ℝ := besselDualOpt

/-- Resonant spherical-shell dual weight `w₁ = (y₀² - 3) / D` at frequency `‖ξ‖ = y₀`. -/
def dualWeightShell : ℝ := (besselRoot5D ^ 2 - 3) / besselDualDen

/-- Normalized 5D extremal radial correlation `F*(r)`: `1` at `r = 0`, and
`w₀ + w₁ Ω₅(y₀ r)` for `r ≠ 0`. -/
def dualNormCorr (r : ℝ) : ℝ :=
  if r = 0 then 1 else dualWeightZero + dualWeightShell * omega5 (besselRoot5D * r)

/-- The 5D extremal correlation kernel `M*(u, v) = B₅* · F*(dist u v)` on `ℝ⁵ × ℝ⁵`. -/
def dualCorrKernel (u v : Space5) : ℝ :=
  besselDualOpt * dualNormCorr (dist u v)

/-- A general 5D quadratic configuration cut supported on `pts : Fin arity → Space5` with
matrix `coeff : Fin arity → Fin arity → ℝ` and nonnegative dual weight `weight ≥ 0`. -/
structure AvoidingCut5D where
  arity : ℕ
  pts : Fin arity → Space5
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

/-- Isotropic `SO(5)` radial Fourier response of `C` at frequency `t ≥ 0`. -/
def AvoidingCut5D.response (C : AvoidingCut5D) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    if dist (C.pts i) (C.pts j) = 1 then 0
    else C.coeff i j * omega5 (dist (C.pts i) (C.pts j) * t)

/-- Expectation `∑ i, ∑ j, C.coeff i j * dualCorrKernel (C.pts i) (C.pts j)` of `C` under `M*`. -/
def AvoidingCut5D.dualExpectation (C : AvoidingCut5D) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * dualCorrKernel (C.pts i) (C.pts j)

end

/-- **Closed-Form Bessel-Extremal Upper Bound on `m₁(ℝ⁵)` (`unitDistanceSupremeDensity ≤ B₅*`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁵` is at most `besselDualOpt = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀) ≈ 0.0422344850146194`,
where `y₀ ∈ (3π/2, 2π)` is the unique first positive zero of `Ω₇(y₀) = 0`. -/
def Claim.unitDistanceDensity5DBesselOptimumBound : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

/-- **Strict 11-Digit Rational Upper Bound `m₁(ℝ⁵) < 2111724251 / 50000000000 = 0.04223448502`**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁵` is strictly below `2111724251 / 50000000000` (`< 42234949 / 1000000000 = 0.042234949`,
strictly improving Davies's October 2026 bound). -/
def Claim.unitDistanceDensity5DBelow2111724251Div50000000000 : Prop :=
  unitDistanceSupremeDensity < 2111724251 / 50000000000

/-- **Twenty-Four-Color Measurable Chromatic Number of `ℝ⁵` (`χ_m(ℝ⁵) ≥ 24`)**:
Every finite cover of `ℝ⁵` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`24 ≤ k`. -/
def Claim.measurableChromaticNumber5DAtLeast24 : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space5),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    24 ≤ k

/-- **Exact Minimax Bessel Barrier for 5D Radial-Derivative and Cut-Augmented Spectral Duals**:
`besselDualOpt` (`> 4223448501 / 100000000000 > 1 / 24`) is the exact minimum objective value across
all cut-augmented 5D spectral dual certificates whose cuts have nonnegative expectation under the
positive-semidefinite correlation kernel `dualCorrKernel`. -/
def Claim.cutAugmentedSpectralDual5DBarrierAtBesselOptimum : Prop :=
  IsLeast
    {B : ℝ | ∃ (c5 c3 cCos : ℝ) (cuts : List AvoidingCut5D),
      (∀ C ∈ cuts, 0 ≤ C.dualExpectation) ∧
      1 ≤ B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
          (cuts.map fun C => C.weight * C.response t).sum}
    besselDualOpt

end TruthMines.Results.UnitDistanceDensity5D
