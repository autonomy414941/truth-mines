module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Bounds.Defs
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Core.Geometry.TorusSpectralDual

/-!
# Statements for 13D Unit-Distance-Avoiding Density, Measurable Chromatic Number, and Hypermetrics

Closed proposition specifications for:
1. The exact closed-form non-consecutive three-Bessel-root upper bound `m₁(ℝ¹³) ≤ B₁₃*`.
2. The certified rational upper bound `m₁(ℝ¹³) < 890424 / 5000000000` and strict improvement over
   Davies (`178119 / 1000178119`).
3. The measurable chromatic number lower bound `χ_m(ℝ¹³) ≥ 5616`.
4. Exact minimax optimality (`IsLeast`) of `besselDualOpt` over all radial-derivative dual profiles
   and all radial + arbitrary-arity pure planar integer hypermetric duals.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity13D

open MeasureTheory Set
open TruthMines.Core.Geometry.EuclideanPeriodization

/-- Thirteen-dimensional Euclidean space `ℝ¹³` equipped with the `L²` norm. -/
abbrev Space13 : Type := Space 13

/-- The closed centered cube `[-L / 2, L / 2]¹³` of side length `L` in `ℝ¹³`. -/
abbrev centeredCube (L : ℝ) : Set Space13 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 13 L

/-- A subset `A ⊆ ℝ¹³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space13) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹³) / L¹³`. -/
noncomputable abbrev upperCubeDensity (A : Set Space13) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The supreme centered-cube upper density `m₁(ℝ¹³)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 13

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹³`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space13 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ¹³)` of thirteen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 13

noncomputable section

/-- Five-dimensional spherical Fourier profile `Ω₅(x)`. -/
def omega5 (x : ℝ) : ℝ :=
  if x = 0 then 1 else (3 * Real.sin x - 3 * x * Real.cos x) / x ^ 3

/-- Seven-dimensional spherical Fourier profile `Ω₇(x)`. -/
def omega7 (x : ℝ) : ℝ :=
  if x = 0 then 1 else ((45 - 15 * x ^ 2) * Real.sin x - 45 * x * Real.cos x) / x ^ 5

/-- Nine-dimensional spherical Fourier profile `Ω₉(x)`. -/
def omega9 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((1575 - 630 * x ^ 2) * Real.sin x + (105 * x ^ 3 - 1575 * x) * Real.cos x) / x ^ 7

/-- Eleven-dimensional spherical Fourier profile `Ω₁₁(x)`. -/
def omega11 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((945 * x ^ 4 - 42525 * x ^ 2 + 99225) * Real.sin x +
      (9450 * x ^ 3 - 99225 * x) * Real.cos x) / x ^ 9

/-- Thirteen-dimensional spherical Fourier profile `Ω₁₃(x)`. -/
def omega13 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((155925 * x ^ 4 - 4365900 * x ^ 2 + 9823275) * Real.sin x +
      (-10395 * x ^ 5 + 1091475 * x ^ 3 - 9823275 * x) * Real.cos x) / x ^ 11

/-- Fifteen-dimensional spherical Fourier profile `Ω₁₅(x)`. -/
def omega15 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else ((-135135 * x ^ 6 + 28378350 * x ^ 4 - 638512875 * x ^ 2 + 1404728325) * Real.sin x +
      (-2837835 * x ^ 5 + 170270100 * x ^ 3 - 1404728325 * x) * Real.cos x) / x ^ 13

/-- An integer hypermetric cut supported on a finite planar configuration. -/
abbrev PlanarHypermetricCut : Type :=
  TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut

/-- Pairwise quadratic matrix entry `Q_{i, j}` of the hypermetric cut `(1/2) * S * (S - 1)`. -/
def PlanarHypermetricCut.coeff (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  if i = j then ((C.b i : ℝ) ^ 2 - (C.b i : ℝ)) / 2
  else ((C.b i : ℝ) * (C.b j : ℝ)) / 2

/-- Pairwise Euclidean distance between planar vertices `pts i` and `pts j`. -/
def PlanarHypermetricCut.pairDist (C : PlanarHypermetricCut) (i j : Fin C.arity) : ℝ :=
  Real.sqrt (((C.pts j).1 - (C.pts i).1) ^ 2 + ((C.pts j).2 - (C.pts i).2) ^ 2)

/-- Radial spectral response `∑_{i, j} Q_{i, j} * omega13 (pairDist i j * t)` at frequency `t`. -/
def PlanarHypermetricCut.response (C : PlanarHypermetricCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * omega13 (C.pairDist i j * t)

/-- The 13D dual spectral profile `H(t)` combining the objective constant `B`, the seven radial
derivative multipliers `(c13, c11, c9, c7, c5, c3, cCos)`, and a list of planar integer
hypermetric cuts. -/
def dualProfile (B c13 c11 c9 c7 c5 c3 cCos : ℝ)
    (cuts : List PlanarHypermetricCut) (t : ℝ) : ℝ :=
  B + c13 * omega13 t + c11 * omega11 t + c9 * omega9 t +
    c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

/-- Degree-12 Bessel radicand `R₁₂(z)` governing the closed-form extremal weights. -/
def besselRadicand (z : ℝ) : ℝ :=
  z ^ 12 + 21 * z ^ 10 + 630 * z ^ 8 + 18900 * z ^ 6 + 496125 * z ^ 4 +
    9823275 * z ^ 2 + 108056025

/-- First positive root `z₁ ≈ 10.5128354081` of `Ω₁₅(z) = 0` in `(3π, 7π/2)`. -/
def firstBesselRoot : ℝ :=
  sInf {z : ℝ | z ∈ Set.Ioo (3 * Real.pi) (7 * Real.pi / 2) ∧ omega15 z = 0}

/-- Second positive root `z₂ ≈ 14.2073924588` of `Ω₁₅(z) = 0` in `(9π/2, 5π)`. -/
def secondBesselRoot : ℝ :=
  sInf {z : ℝ | z ∈ Set.Ioo (9 * Real.pi / 2) (5 * Real.pi) ∧ omega15 z = 0}

/-- Fifth positive root `z₅ ≈ 24.2627680424` of `Ω₁₅(z) = 0` in `(15π/2, 8π)`. -/
def fifthBesselRoot : ℝ :=
  sInf {z : ℝ | z ∈ Set.Ioo (15 * Real.pi / 2) (8 * Real.pi) ∧ omega15 z = 0}

/-- Positive Lagrange denominator weight `c_{L,1} = √R₁₂(z₁) / ((z₂² - z₁²)(z₅² - z₁²))`. -/
def lagrangeCoeffFirst : ℝ :=
  Real.sqrt (besselRadicand firstBesselRoot) /
    ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2))

/-- Positive Lagrange denominator weight `c_{L,2} = √R₁₂(z₂) / ((z₂² - z₁²)(z₅² - z₂²))`. -/
def lagrangeCoeffSecond : ℝ :=
  Real.sqrt (besselRadicand secondBesselRoot) /
    ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2))

/-- Positive Lagrange denominator weight `c_{L,5} = √R₁₂(z₅) / ((z₅² - z₁²)(z₅² - z₂²))`. -/
def lagrangeCoeffFifth : ℝ :=
  Real.sqrt (besselRadicand fifthBesselRoot) /
    ((fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2))

/-- Closed-form optimal 13D three-root Bessel dual constant
`B₁₃* ≈ 0.00017808471255195103`, governed by the non-consecutive root triple `(z₁, z₂, z₅)`. -/
def besselDualOpt : ℝ :=
  (1 + firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 / 10395 +
    secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst / 10395 +
    firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond / 10395 +
    firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth / 10395)⁻¹

end

/-! ## Claims -/

/-- Exact closed-form non-consecutive three-Bessel-root upper bound `m₁(ℝ¹³) ≤ B₁₃*`. -/
def Claim.unitDistanceSupremeDensity_le_besselDualOpt : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

/-- Certified rational world-record upper bound `m₁(ℝ¹³) < 890424 / 5000000000 = 0.0001780848`. -/
def Claim.unitDistanceSupremeDensity_lt_rational : Prop :=
  unitDistanceSupremeDensity < (890424 : ℝ) / 5000000000

/-- Strict improvement over Davies's October 2026 bound `178119 / 1000178119`. -/
def Claim.unitDistanceSupremeDensity_lt_davies : Prop :=
  unitDistanceSupremeDensity < (178119 : ℝ) / 1000178119

/-- Measurable chromatic number lower bound `χ_m(ℝ¹³) ≥ 5616`. -/
def Claim.measurableChromaticNumber_ge_5616 : Prop :=
  5616 ≤ measurableChromaticNumber

/-- Exact minimax optimality of `besselDualOpt` over all 13D radial-derivative dual profiles. -/
def Claim.isLeast_radialDual_besselDualOpt : Prop :=
  IsLeast
    {B : ℝ | ∃ c13 c11 c9 c7 c5 c3 cCos : ℝ,
      1 ≤ dualProfile B c13 c11 c9 c7 c5 c3 cCos [] 0 ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ dualProfile B c13 c11 c9 c7 c5 c3 cCos [] t}
    besselDualOpt

/-- Exact minimax optimality of `besselDualOpt` over all radial + arbitrary-arity pure planar
integer hypermetric duals in `ℝ¹³` (resolution of Crocker 2026). -/
def Claim.isLeast_pureHypermetricDual_besselDualOpt : Prop :=
  IsLeast
    {B : ℝ | ∃ (c13 c11 c9 c7 c5 c3 cCos : ℝ)
        (cuts : List PlanarHypermetricCut),
      (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
      1 ≤ dualProfile B c13 c11 c9 c7 c5 c3 cCos cuts 0 ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ dualProfile B c13 c11 c9 c7 c5 c3 cCos cuts t}
    besselDualOpt

end TruthMines.Results.UnitDistanceDensity13D
