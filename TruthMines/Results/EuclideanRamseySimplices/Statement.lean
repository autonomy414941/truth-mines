module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for Higher-Dimensional Euclidean Ramsey Simplex-Avoiding Sets

Defines `IsUnitSimplex`, `IsUnitSimplexAvoiding`, `unitSimplexDensitySet`,
`unitSimplexSupremeDensity`, `IsMeasurableUnitSimplexColoring`, and
`measurableSimplexChromaticNumber`, and registers 12 settled unconditional bounds (8 density upper
bounds on `α(ℝ^d, k)` and 4 measurable chromatic number lower bounds on `χ_m(ℝ^d, k)`) across
`d ∈ {8, 24}` and `k ∈ {4, 5, 6, 7, 8, 9}`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.EuclideanRamseySimplices

open MeasureTheory TruthMines.Core.Geometry.EuclideanPeriodization

/-- A configuration `f : Fin k → ℝ^d` is a unit regular `k`-simplex if every pair of distinct
vertices lies at Euclidean distance `1`. -/
def IsUnitSimplex {d : ℕ} (k : ℕ) (f : Fin k → Space d) : Prop :=
  ∀ i j : Fin k, i ≠ j → dist (f i) (f j) = 1

/-- A subset `A ⊆ ℝ^d` avoids unit regular `k`-simplices if no `f : Fin k → ℝ^d` with image in `A`
forms a unit regular `k`-simplex. -/
def IsUnitSimplexAvoiding {d : ℕ} (k : ℕ) (A : Set (Space d)) : Prop :=
  ∀ f : Fin k → Space d, (∀ i : Fin k, f i ∈ A) → ¬ IsUnitSimplex k f

/-- Centered-cube upper densities of all Lebesgue-measurable unit-`k`-simplex-avoiding sets in `ℝ^d`. -/
def unitSimplexDensitySet (d k : ℕ) : Set ℝ :=
  {r : ℝ | ∃ A : Set (Space d),
    NullMeasurableSet A volume ∧ IsUnitSimplexAvoiding k A ∧ r = upperCubeDensity A}

/-- Supreme centered-cube upper density `α(ℝ^d, k)` over all Lebesgue-measurable subsets of `ℝ^d`
avoiding unit regular `k`-simplices. -/
noncomputable def unitSimplexSupremeDensity (d k : ℕ) : ℝ :=
  sSup (unitSimplexDensitySet d k)

/-- A proper Lebesgue-measurable `r`-coloring of the unit regular `k`-simplex hypergraph on `ℝ^d`:
every color class is `NullMeasurableSet · volume` and no unit regular `k`-simplex is monochromatic. -/
def IsMeasurableUnitSimplexColoring {d : ℕ} (k r : ℕ) (c : Space d → Fin r) : Prop :=
  (∀ i : Fin r, NullMeasurableSet (c ⁻¹' {i}) volume) ∧
    (∀ f : Fin k → Space d, IsUnitSimplex k f → ¬ ∃ i : Fin r, ∀ j : Fin k, c (f j) = i)

/-- Measurable Euclidean Ramsey simplex chromatic number `χ_m(ℝ^d, k)`. -/
noncomputable def measurableSimplexChromaticNumber (d k : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ c : Space d → Fin r, IsMeasurableUnitSimplexColoring k r c}

/-- **Unconditional `791 / 5000 = 0.1582` Upper Bound on `α(ℝ⁸, 4)`**. -/
def Claim.euclideanRamseySimplex8Dk4Bound791Div5000 : Prop :=
  unitSimplexSupremeDensity 8 4 ≤ 791 / 5000

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 4) ≥ 7`**. -/
def Claim.measurableSimplexChromatic8Dk4AtLeast7 : Prop :=
  7 ≤ measurableSimplexChromaticNumber 8 4

/-- **Unconditional `2553 / 10000 = 0.2553` Upper Bound on `α(ℝ⁸, 5)`**. -/
def Claim.euclideanRamseySimplex8Dk5Bound2553Div10000 : Prop :=
  unitSimplexSupremeDensity 8 5 ≤ 2553 / 10000

/-- **Unconditional `141 / 400 = 0.3525` Upper Bound on `α(ℝ⁸, 6)`**. -/
def Claim.euclideanRamseySimplex8Dk6Bound141Div400 : Prop :=
  unitSimplexSupremeDensity 8 6 ≤ 141 / 400

/-- **Unconditional `241 / 500 = 0.482` Upper Bound on `α(ℝ⁸, 7)`**. -/
def Claim.euclideanRamseySimplex8Dk7Bound241Div500 : Prop :=
  unitSimplexSupremeDensity 8 7 ≤ 241 / 500

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 7) ≥ 3`**. -/
def Claim.measurableSimplexChromatic8Dk7AtLeast3 : Prop :=
  3 ≤ measurableSimplexChromaticNumber 8 7

/-- **Unconditional `6601 / 10000 = 0.6601` Upper Bound on `α(ℝ⁸, 8)`**. -/
def Claim.euclideanRamseySimplex8Dk8Bound6601Div10000 : Prop :=
  unitSimplexSupremeDensity 8 8 ≤ 6601 / 10000

/-- **Unconditional `4029 / 5000 = 0.8058` Upper Bound on `α(ℝ⁸, 9)`**. -/
def Claim.euclideanRamseySimplex8Dk9Bound4029Div5000 : Prop :=
  unitSimplexSupremeDensity 8 9 ≤ 4029 / 5000

/-- **Unconditional `2579 / 100000 = 0.02579` Upper Bound on `α(ℝ²⁴, 5)`**. -/
def Claim.euclideanRamseySimplex24Dk5Bound2579Div100000 : Prop :=
  unitSimplexSupremeDensity 24 5 ≤ 2579 / 100000

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 5) ≥ 39`**. -/
def Claim.measurableSimplexChromatic24Dk5AtLeast39 : Prop :=
  39 ≤ measurableSimplexChromaticNumber 24 5

/-- **Unconditional `457 / 10000 = 0.0457` Upper Bound on `α(ℝ²⁴, 6)`**. -/
def Claim.euclideanRamseySimplex24Dk6Bound457Div10000 : Prop :=
  unitSimplexSupremeDensity 24 6 ≤ 457 / 10000

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 6) ≥ 22`**. -/
def Claim.measurableSimplexChromatic24Dk6AtLeast22 : Prop :=
  22 ≤ measurableSimplexChromaticNumber 24 6

end TruthMines.Results.EuclideanRamseySimplices
