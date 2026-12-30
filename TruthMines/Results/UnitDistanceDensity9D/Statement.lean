module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Core.Geometry.TorusSpectralDual

set_option autoImplicit false

/-!
# Statements for 9D Unit-Distance-Avoiding Density, Measurable Chromatic Number, and Hypermetrics

Declares the 9D Euclidean unit-distance-avoiding density and measurable coloring abbreviations,
ultraspherical Fourier radial kernels `Ω₅..Ω₁₁`, planar integer hypermetric cuts and dual spectral
profile `dualProfile`, the first two positive roots `firstBesselRoot9D` and `secondBesselRoot9D`
of `Ω₁₁`, the closed-form two-Bessel-root constant `besselDualOpt`, and the settled claims
(`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity9D

open MeasureTheory Filter Topology Set
open TruthMines.Core.Geometry.EuclideanPeriodization

/-- Nine-dimensional Euclidean space `ℝ⁹` equipped with the `L²` norm. -/
abbrev Space9 : Type := Space 9

/-- The closed centered cube `[-L / 2, L / 2]⁹` of side length `L` in `ℝ⁹`. -/
abbrev centeredCube (L : ℝ) : Set Space9 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 9 L

/-- A subset `A ⊆ ℝ⁹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space9) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]⁹`. -/
noncomputable abbrev cubeDensityAt (A : Set Space9) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁹) / L⁹`. -/
noncomputable abbrev upperCubeDensity (A : Set Space9) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁹`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 9

/-- The supreme centered-cube upper density `m₁(ℝ⁹)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁹`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 9

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ⁹`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space9 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ⁹)` of nine-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space9 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 9

noncomputable section

/-- Five-dimensional spherical Fourier profile `Ω₅(x) = 3 (sin x - x cos x) / x³` (`Ω₅(0) = 1`). -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3 * (Real.sin x - x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile
`Ω₇(x) = 15 ((3 - x²) sin x - 3 x cos x) / x⁵` (`Ω₇(0) = 1`). -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5

/-- Nine-dimensional spherical Fourier profile
`Ω₉(x) = 105 ((15 - 6 x²) sin x - (15 x - x³) cos x) / x⁷` (`Ω₉(0) = 1`). -/
def omega9 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else 105 * ((15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x) / x ^ 7

/-- Eleven-dimensional spherical Fourier profile
`Ω₁₁(x) = 945 ((105 - 45 x² + x⁴) sin x - (105 x - 10 x³) cos x) / x⁹` (`Ω₁₁(0) = 1`). -/
def omega11 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else 945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x - (105 * x - 10 * x ^ 3) * Real.cos x) / x ^ 9

abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega9 (C.pairDist i j * t)

/-- The 9D dual spectral profile `H(t)` combining the objective constant `B`, the five radial
derivative multipliers `(c9, c7, c5, c3, cCos)` on `(omega9, omega7, omega5, Real.sinc, Real.cos)`,
and a list of planar integer hypermetric cuts. -/
def dualProfile (B c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

/-- Even quartic coefficient `P₄(z) = z⁴ - 45 z² + 105` of `sin z` in `z⁹ Ω₁₁(z) / 945`. -/
def besselQuartic (z : ℝ) : ℝ :=
  z ^ 4 - 45 * z ^ 2 + 105

/-- Odd cubic coefficient `Q₃(z) = 10 z³ - 105 z` of `cos z` in `z⁹ Ω₁₁(z) / 945`. -/
def besselCubic (z : ℝ) : ℝ :=
  10 * z ^ 3 - 105 * z

/-- Positive-coefficient octic radicand
`R₈(z) = P₄(z)² + Q₃(z)² = z⁸ + 10 z⁶ + 135 z⁴ + 1575 z² + 11025`. -/
def besselRadicand (z : ℝ) : ℝ :=
  z ^ 8 + 10 * z ^ 6 + 135 * z ^ 4 + 1575 * z ^ 2 + 11025

/-- Trigonometric numerator `g₁₁(z) = P₄(z) sin z + Q₃(z) cos z` satisfying
`omega11 z = 945 * omega11Num z / z⁹` for `z ≠ 0`. -/
def omega11Num (z : ℝ) : ℝ :=
  besselQuartic z * Real.sin z + besselCubic z * Real.cos z

theorem exists_firstBesselRoot9D :
    ∃ z : ℝ, z ∈ Set.Ioo (5 * Real.pi / 2) (3 * Real.pi) ∧ omega11 z = 0 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcont : Continuous omega11Num := by
    unfold omega11Num besselQuartic besselCubic; fun_prop
  have h5 : omega11Num (5 * Real.pi / 2) > 0 := by
    have hsin : Real.sin (5 * Real.pi / 2) = 1 := by
      have : 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (5 * Real.pi / 2) = 0 := by
      have : 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi_div_two]
    unfold omega11Num besselQuartic besselCubic
    rw [hsin, hcos]
    have hsq : (5 * Real.pi / 2) ^ 2 > 56 := by nlinarith
    nlinarith
  have h3 : omega11Num (3 * Real.pi) < 0 := by
    have hsin : Real.sin (3 * Real.pi) = 0 := by
      have : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_pi]
    have hcos : Real.cos (3 * Real.pi) = -1 := by
      have : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi]
    unfold omega11Num besselQuartic besselCubic
    rw [hsin, hcos]
    have hsq : (3 * Real.pi) ^ 2 > 81 := by nlinarith
    nlinarith
  have hivt := intermediate_value_Icc' (show 5 * Real.pi / 2 ≤ 3 * Real.pi by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (omega11Num (3 * Real.pi)) (omega11Num (5 * Real.pi / 2))
      from ⟨h3.le, h5.le⟩)
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hza : z ≠ 5 * Real.pi / 2 := by rintro rfl; linarith
  have hzb : z ≠ 3 * Real.pi := by rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo (5 * Real.pi / 2) (3 * Real.pi) :=
    ⟨lt_of_le_of_ne hz_mem.1 hza.symm, lt_of_le_of_ne hz_mem.2 hzb⟩
  have hz_ne : z ≠ 0 := by linarith [hz_ioo.1]
  refine ⟨z, hz_ioo, ?_⟩
  have hnum : (105 - 45 * z ^ 2 + z ^ 4) * Real.sin z - (105 * z - 10 * z ^ 3) * Real.cos z =
      omega11Num z := by
    unfold omega11Num besselQuartic besselCubic; ring
  simp [omega11, hz_ne, hnum, hz_zero]

/-- First positive root `z₁ ≈ 8.1825614526` of `Ω₁₁(z) = 0`. -/
def firstBesselRoot9D : ℝ :=
  Classical.choose exists_firstBesselRoot9D

theorem exists_secondBesselRoot9D :
    ∃ z : ℝ, z ∈ Set.Ioo (7 * Real.pi / 2) (4 * Real.pi) ∧ omega11 z = 0 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcont : Continuous omega11Num := by
    unfold omega11Num besselQuartic besselCubic; fun_prop
  have h7 : omega11Num (7 * Real.pi / 2) < 0 := by
    have hsin : Real.sin (7 * Real.pi / 2) = -1 := by
      have : 7 * Real.pi / 2 = (Real.pi / 2 + Real.pi) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (7 * Real.pi / 2) = 0 := by
      have : 7 * Real.pi / 2 = (Real.pi / 2 + Real.pi) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    unfold omega11Num besselQuartic besselCubic
    rw [hsin, hcos]
    have hsq : (7 * Real.pi / 2) ^ 2 > 110 := by nlinarith
    nlinarith
  have h4 : omega11Num (4 * Real.pi) > 0 := by
    have hsin : Real.sin (4 * Real.pi) = 0 := by
      have : 4 * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
    have hcos : Real.cos (4 * Real.pi) = 1 := by
      have : 4 * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_two_pi]
    unfold omega11Num besselQuartic besselCubic
    rw [hsin, hcos]
    have hsq : (4 * Real.pi) ^ 2 > 144 := by nlinarith
    nlinarith
  have hivt := intermediate_value_Icc (show 7 * Real.pi / 2 ≤ 4 * Real.pi by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (omega11Num (7 * Real.pi / 2)) (omega11Num (4 * Real.pi))
      from ⟨h7.le, h4.le⟩)
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hza : z ≠ 7 * Real.pi / 2 := by rintro rfl; linarith
  have hzb : z ≠ 4 * Real.pi := by rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo (7 * Real.pi / 2) (4 * Real.pi) :=
    ⟨lt_of_le_of_ne hz_mem.1 hza.symm, lt_of_le_of_ne hz_mem.2 hzb⟩
  have hz_ne : z ≠ 0 := by linarith [hz_ioo.1]
  refine ⟨z, hz_ioo, ?_⟩
  have hnum : (105 - 45 * z ^ 2 + z ^ 4) * Real.sin z - (105 * z - 10 * z ^ 3) * Real.cos z =
      omega11Num z := by
    unfold omega11Num besselQuartic besselCubic; ring
  simp [omega11, hz_ne, hnum, hz_zero]

/-- Second positive root `z₂ ≈ 11.7049071546` of `Ω₁₁(z) = 0`. -/
def secondBesselRoot9D : ℝ :=
  Classical.choose exists_secondBesselRoot9D

/-- Closed-form optimal 9D two-root Bessel dual constant `B₉* ≈ 0.0028018681354618317`, defined by
`(B₉*)⁻¹ = 1 + z₁² z₂² / 105 + (z₂² √R₈(z₁) + z₁² √R₈(z₂)) / (105 (z₂² - z₁²))`. -/
def besselDualOpt : ℝ :=
  (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
    (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
      firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
      (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)))⁻¹

end

/-- **Closed-Form Two-Bessel-Root Upper Bound on `m₁(ℝ⁹)` (`unitDistanceSupremeDensity ≤ B₉*`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁹` is at most `besselDualOpt` (`B₉* ≈ 0.00280186813546`), governed by the first two positive
zeros `firstBesselRoot9D` and `secondBesselRoot9D` of `Ω₁₁`. -/
def Claim.unitDistanceDensity9DBesselOptimumBound : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

/-- **Certified Rational World-Record Upper Bound `m₁(ℝ⁹) < 14009341 / 5000000000 = 0.0028018682`**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁹` is strictly below `14009341 / 5000000000` (`< 14009487 / 5000000000 = 0.0028018974`, strictly
improving James Davies's October 2026 bound, `arXiv:2610.12301v1`, Table 1). -/
def Claim.unitDistanceDensity9DBelowRationalRecord : Prop :=
  unitDistanceSupremeDensity < (14009341 : ℝ) / 5000000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁹) ≥ 357`**:
Every proper Lebesgue-measurable unit-distance-avoiding coloring of nine-dimensional Euclidean
space requires at least `357` colors. -/
def Claim.measurableChromaticNumber9DAtLeast357 : Prop :=
  357 ≤ measurableChromaticNumber

/-- **All-Arity Pure Hypermetric Insensitivity at `d = 9` (Resolution of Crocker 2026)**:
`besselDualOpt` (`> 28018681 / 10¹⁰ > 1 / 357`) is the exact minimum objective value across all
9D radial-derivative dual profiles augmented by arbitrary finite lists of pure planar integer
hypermetric cuts (`∑ i, C.b i = 1`, of arbitrary arity `C.arity : ℕ`). -/
def Claim.allArityHypermetricInsensitivity9D : Prop :=
  IsLeast
    {B : ℝ | ∃ (c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut),
      (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
      1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0 ∧
      ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t}
    besselDualOpt

end TruthMines.Results.UnitDistanceDensity9D
