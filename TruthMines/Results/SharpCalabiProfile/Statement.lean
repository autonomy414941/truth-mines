/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp finite-window form of Calabi's focusing criterion

Write K for nonnegative normalized radial Ricci curvature. A positive
supersolution of y'' + K y = 0 is the scalar comparison condition on
a ray free of conjugate points. We optimize ∫ √K over a prescribed
interior interval. The domain of the comparison may end at finite
affine distance or continue to infinity. No endpoint regularity is
assumed in the bound.

At r = 0 this sharpens the finite-form estimate of Calabi, *On Ricci
curvature and geodesics* (1967), as stated in Bianchini, Mari and
Rigoli, *Some generalizations of Calabi compactness theorem*, (1.18).
The proof also gives a weighted square-distance remainder and
nonattainment, with sharpness witnessed by smooth potentials supported
on the window which admit positive exact solutions.
-/

@[expose] public section

open Real Set
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

/-- For r = 0 the domain is the entire positive half-line.
For positive r the right endpoint is 1/r. -/
def ray (r : ℝ) : Set ℝ := {x | 0 < x ∧ r * x < 1}

/-- Nonnegative focusing potential admitting a positive supersolution. -/
def Admissible (r : ℝ) (K : ℝ → ℝ) : Prop :=
  ContinuousOn K (ray r) ∧ (∀ x ∈ ray r, 0 ≤ K x) ∧
  ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y (ray r) ∧
    ∀ x ∈ ray r, 0 < y x ∧ deriv (deriv y) x + K x * y x ≤ 0

/-- Smooth witnesses solve the Jacobi equation with equality. -/
def Model (r a b : ℝ) (K : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ K (ray r) ∧
  (∀ x ∈ ray r, x ∉ Ioo a b → K x = 0) ∧
  ∃ y : ℝ → ℝ, ContDiffOn ℝ ∞ y (ray r) ∧
    ∀ x ∈ ray r, 0 < y x ∧ deriv (deriv y) x + K x * y x = 0

def bound (r a b : ℝ) : ℝ :=
  arcosh √(b * (1 - r * a) / (a * (1 - r * b)))

/-- Optimal profile for the square root of the potential on [a,b]. -/
def profile (r a b x : ℝ) : ℝ :=
  √(b * (b - a) * (1 - r * a)) /
    (2 * b * x - (1 + r * (b - a)) * x ^ 2 - a * b)

def mass (a b : ℝ) (K : ℝ → ℝ) : ℝ := ∫ x in a..b, √(K x)

def defect (r a b : ℝ) (K : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, (√(K x) - profile r a b x) ^ 2 / (2 * profile r a b x)

/-- Sharp strict bound with stability, and optimality at every window,
even for smooth localized potentials with positive exact Jacobi fields. -/
def Claim.sharp_calabi_profile : Prop :=
  ∀ r a b : ℝ, 0 ≤ r → 0 < a → a < b → r * b < 1 →
    (∀ K : ℝ → ℝ, Admissible r K →
      0 ≤ defect r a b K ∧ mass a b K + defect r a b K < bound r a b) ∧
    ∀ c < bound r a b, ∃ K : ℝ → ℝ,
      Admissible r K ∧ Model r a b K ∧ c < mass a b K

end
end TruthMines.Results.SharpCalabiProfile
