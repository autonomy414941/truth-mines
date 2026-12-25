module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Order.LocalExtr

set_option autoImplicit false

/-!
# Statements for Modes, Conditional Bimodality, and Total Positivity of the Bivariate F Distribution

Declares the El-Bassiouny–Jones bivariate `F` density, conditional densities, total positivity of
order two (`TP₂`), bimodal local-extremum predicates, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

open Filter Set

namespace TruthMines.Results.BivariateFModes

/-- Normalizing constant `K = Γ(M) Γ(U) / (Γ(a) Γ(b) Γ(c) Γ(C))` in `(x, y)` coordinates, where
`a = n₁/2`, `b = n₂/2`, `c = ν₁/2`, `e = (ν₂ - ν₁)/2`, `U = a + c`, `C = U + e`, `M = C + b`. -/
noncomputable def bivariateFNormConst (n₁ n₂ ν₁ ν₂ : ℝ) : ℝ :=
  let a := n₁ / 2
  let b := n₂ / 2
  let c := ν₁ / 2
  let e := (ν₂ - ν₁) / 2
  let U := a + c
  let C := U + e
  let M := C + b
  Real.Gamma M * Real.Gamma U / (Real.Gamma a * Real.Gamma b * Real.Gamma c * Real.Gamma C)

/-- Density `f(x, y)` of the scaled pair `(x, y) = (n₁ F₁ / ν₁, n₂ F₂ / ν₂)` on `[0, ∞)²`
(and `0` outside `[0, ∞)²`), defined directly by the Beta expectation `K x^(a-1) y^(b-1) E[(1+y+Tx)^(-M)]`. -/
noncomputable def bivariateFDensityXY (n₁ n₂ ν₁ ν₂ x y : ℝ) : ℝ :=
  let a := n₁ / 2
  let b := n₂ / 2
  let c := ν₁ / 2
  let e := (ν₂ - ν₁) / 2
  let U := a + c
  let M := U + e + b
  if 0 ≤ x ∧ 0 ≤ y then
    bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
      (if e = 0 then (1 + y + x) ^ (-M)
       else ∫ t in Set.Ioo (0 : ℝ) 1,
         (1 + y + t * x) ^ (-M) * ProbabilityTheory.betaPDFReal U e t)
  else 0

/-- Joint density `f_F(F₁, F₂)` of the El-Bassiouny–Jones bivariate F distribution with degrees
of freedom `(n₁, n₂, ν₁, ν₂)` (`ν₁ ≤ ν₂`), extended by continuity to `[0, ∞)²` when `n₁, n₂ ≥ 2`. -/
noncomputable def bivariateFDensity (n₁ n₂ ν₁ ν₂ F₁ F₂ : ℝ) : ℝ :=
  if 0 ≤ F₁ ∧ 0 ≤ F₂ then
    (n₁ * n₂ / (ν₁ * ν₂)) *
      bivariateFDensityXY n₁ n₂ ν₁ ν₂ (n₁ * F₁ / ν₁) (n₂ * F₂ / ν₂)
  else 0

/-- Normalized conditional probability density of `F₂` given `F₁ = f₁` on `(0, ∞)`. -/
noncomputable def condDensityF2GivenF1 (n₁ n₂ ν₁ ν₂ f₁ f₂ : ℝ) : ℝ :=
  bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ f₂ /
    ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u

/-- Normalized conditional probability density of `F₁` given `F₂ = f₂` on `(0, ∞)`. -/
noncomputable def condDensityF1GivenF2 (n₁ n₂ ν₁ ν₂ f₂ f₁ : ℝ) : ℝ :=
  bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ f₂ /
    ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂

/-- Total positivity of order two (`TP₂`) on the open positive quadrant `(0, ∞)²`. -/
def IsTP2OnOpenQuadrant (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ < x₂ → 0 < y₁ → y₁ < y₂ →
    F x₁ y₂ * F x₂ y₁ ≤ F x₁ y₁ * F x₂ y₂

/-- A function `g : ℝ → ℝ` on `(0, ∞)` has **two strict local modes separated by a strict
local minimum**: there exist `0 < m₁ < u < m₂` dividing `(0, ∞)` into four strict monotonicity
intervals `(0, m₁]`, `[m₁, u]`, `[u, m₂]`, `[m₂, ∞)`, making `m₁, m₂` strict local maxima on
`(0, u)` and `(u, ∞)` (and the unique local maxima of `g` on `(0, ∞)`) and `u` a strict local
minimum on `(m₁, m₂)` (and the unique local minimum of `g` on `(0, ∞)`). -/
def HasTwoStrictModesSeparatedByStrictMin (g : ℝ → ℝ) : Prop :=
  ∃ m₁ u m₂ : ℝ,
    0 < m₁ ∧ m₁ < u ∧ u < m₂ ∧
    StrictMonoOn g (Set.Ioc 0 m₁) ∧
    StrictAntiOn g (Set.Icc m₁ u) ∧
    StrictMonoOn g (Set.Icc u m₂) ∧
    StrictAntiOn g (Set.Ici m₂) ∧
    (∀ x ∈ Set.Ioo 0 u, x ≠ m₁ → g x < g m₁) ∧
    (∀ x ∈ Set.Ioo m₁ m₂, x ≠ u → g u < g x) ∧
    (∀ x ∈ Set.Ioi u, x ≠ m₂ → g x < g m₂) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ), IsLocalMaxOn g (Set.Ioi 0) x ↔ (x = m₁ ∨ x = m₂)) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ), IsLocalMinOn g (Set.Ioi 0) x ↔ x = u)

/-- Joint and boundary modes, radial strict descent, axis divergence below degree two,
opposite-direction conditional unimodality, and the sharp total-positivity (`TP₂`) boundary
`ν₂ - ν₁ ∈ {0} ∪ [2, ∞)` for the El-Bassiouny–Jones bivariate `F` distribution. -/
def Claim.bivariateFJointModesAndTP2Classification : Prop :=
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 2 ≤ n₁ → 2 ≤ n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (ContinuousOn (fun p : ℝ × ℝ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)
      (Ici 0 ×ˢ Ici 0) ∧
      closure (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ici 0 ×ˢ Ici 0) ∧
    (∃ F₁Star F₂Star : ℝ,
      0 ≤ F₁Star ∧ 0 ≤ F₂Star ∧
      ((0 < F₁Star ∧ 0 < F₂Star) ↔ (2 < n₁ ∧ 2 < n₂)) ∧
      (∀ F₁ F₂ : ℝ, (F₁, F₂) ≠ (F₁Star, F₂Star) →
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁Star F₂Star) ∧
      (∀ F₁ F₂ : ℝ, 0 ≤ F₁ → 0 ≤ F₂ → (F₁, F₂) ≠ (F₁Star, F₂Star) →
        StrictAntiOn (fun t : ℝ ↦
          bivariateFDensity n₁ n₂ ν₁ ν₂
            ((1 - t) * F₁Star + t * F₁) ((1 - t) * F₂Star + t * F₂))
          (Icc 0 1)) ∧
      (n₁ = 2 ∧ 2 < n₂ → F₁Star = 0 ∧ F₂Star = ν₂ * (n₂ - 2) / (n₂ * (ν₂ + 4))))) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (n₁ < 2 → ∀ F₂ > 0,
      Tendsto (fun F₁ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (nhdsWithin 0 (Ioi 0)) atTop) ∧
    (n₂ < 2 → ∀ F₁ > 0,
      Tendsto (fun F₂ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (nhdsWithin 0 (Ioi 0)) atTop) ∧
    (n₁ < 2 ∨ n₂ < 2 →
      (∀ B : ℝ, ∃ F₁ > 0, ∃ F₂ > 0, B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) ∧
      ¬ ∃ p : ℝ × ℝ, ∀ F₁ > 0, ∀ F₂ > 0,
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ ≤ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ f₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ → 0 < f₂ →
    (n₁ ≤ 2 → StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ioi 0)) ∧
    (2 < n₁ → ∃ f₁Star : ℝ, 0 < f₁Star ∧
      StrictMonoOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ioc 0 f₁Star) ∧
      StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ici f₁Star) ∧
      ∀ f₁ ∈ Ioi (0 : ℝ), f₁ ≠ f₁Star →
        condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁ <
          condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁Star)) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (IsTP2OnOpenQuadrant (bivariateFDensity n₁ n₂ ν₁ ν₂) ↔
      (ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁)) ∧
    ((ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁) →
      (∀ F₁ > 0, ∀ F₂ > 0,
        0 < deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁) ∧
      (∀ ⦃F₁ F₁' F₂ F₂' : ℝ⦄, 0 < F₁ → F₁ < F₁' → 0 < F₂ → F₂ < F₂' →
        0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂)) ∧
    (0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 →
      ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0))

/-- For `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)`, the conditional density of `F₂` given `F₁ = 100`
has exactly two strict local modes separated by a strict local minimum (isolated to width `10⁻³`
in `y = 50 F₂ / 41`), and this bimodal structure persists on an open interval of `F₁` about `100`,
disproving the conditional unimodality assertion in §2.6 of El-Bassiouny and Jones (2009). -/
def Claim.bivariateFConditionalBimodality : Prop :=
  HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 100) ∧
  (∃ m₁ u m₂ : ℝ,
    50 * m₁ / 41 ∈ Ioo (19744 / 1000 : ℝ) (19745 / 1000 : ℝ) ∧
    50 * u / 41 ∈ Ioo (31395 / 1000 : ℝ) (31396 / 1000 : ℝ) ∧
    50 * m₂ / 41 ∈ Ioo (39327 / 1000 : ℝ) (39328 / 1000 : ℝ) ∧
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Ioc 0 m₁) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Icc m₁ u) ∧
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Icc u m₂) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Ici m₂)) ∧
  (∃ δ > 0, ∀ f₁ ∈ Ioo (100 - δ) (100 + δ),
    HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 f₁))

end TruthMines.Results.BivariateFModes
