module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements for Symmetry Breaking in Newton's Problem of Least Resistance

Declares the concave height formulation on the unit disk (`disk`, `Admissible`,
`Radial`, `speed`, `resistance`, `minimum`, `radialMinimum`) and the three claims
`Claim.lower_bound`, `Claim.short_body_bounds`, and `Claim.cubic_symmetry_gap`.
-/

@[expose] public noncomputable section

open scoped Classical Real
open MeasureTheory Set Metric

namespace TruthMines.Results.NewtonResistance

def disk : Set ℂ := ball 0 1

/-- Concavity and the height constraint are imposed only on the open disk. -/
def Admissible (M : ℝ) (u : ℂ → ℝ) : Prop :=
  ConcaveOn ℝ disk u ∧ ∀ x ∈ disk, 0 ≤ u x ∧ u x ≤ M

def Radial (u : ℂ → ℝ) : Prop := ∀ x ∈ disk, ∀ y ∈ disk, ‖x‖ = ‖y‖ → u x = u y

def speed (u : ℂ → ℝ) (x : ℂ) := ‖fderiv ℝ u x‖

def resistance (u : ℂ → ℝ) := ∫ x in disk, (1 + speed u x ^ 2)⁻¹

def minimum (M : ℝ) : ℝ := sInf (resistance '' {u | Admissible M u})

def radialMinimum (M : ℝ) : ℝ :=
  sInf (resistance '' {u | Admissible M u ∧ Radial u})

/-- Every admissible body pays the quadratic correction, with a uniform
cubic error and no symmetry restriction. -/
def Claim.lower_bound : Prop :=
  ∀ {M : ℝ} {u : ℂ → ℝ}, Admissible M u → M ≤ 1 / 10000 →
    π * (1 - M + M ^ 2 / 2 - 10 * M ^ 3) ≤ resistance u

/-- Short-body sandwich for the unrestricted and radial infima. -/
def Claim.short_body_bounds : Prop :=
  ∀ {M : ℝ}, 0 < M → M ≤ 1 / 1000000000 →
    π * (1 - M + M ^ 2 / 2 - 10 * M ^ 3) ≤ minimum M ∧
    minimum M + π * M ^ 3 / 100000000 ≤ radialMinimum M ∧
    radialMinimum M ≤ π * (1 - M + M ^ 2 / 2)

/-- The order of the resistance gap between radial and unrestricted bodies as `M → 0`
is exact cubic (`Θ(M³)`). -/
def Claim.cubic_symmetry_gap : Prop :=
  ∀ {M : ℝ}, 0 < M → M ≤ 1 / 1000000000 →
    π * M ^ 3 / 100000000 ≤ radialMinimum M - minimum M ∧
    radialMinimum M - minimum M ≤ 10 * π * M ^ 3

end TruthMines.Results.NewtonResistance
