module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Reduced Real Bessel Power-Series Definitions

Shared definitions extracted from `BesselZeroRatio.lean` for reuse in
`TruthMines.Results.DirichletEigenvalueRatioBounds.BesselZeroRatio` and
`TruthMines.Results.PPWEigenvalueSumConjecture.Statement.Certificate`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

/-- Real part of Mathlib's Bessel function of the first kind `Complex.besselJ n` on `ℝ`. -/
def realBesselJ (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.besselJ (n : ℂ) (x : ℂ)).re

/-- Absolute value factor `y ^ k / (k! * (k + m)!)` of the `k`-th term in `J_m(z) / (z / 2) ^ m`
at `y = (z / 2) ^ 2`. -/
def besselAbsTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  y ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Signed `k`-th term `(-y) ^ k / (k! * (k + m)!)` in `J_m(z) / (z / 2) ^ m`. -/
def besselSeriesTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (-y) ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Reduced real Bessel power series `∑' k, (-y) ^ k / (k! * (k + m)!)`. -/
def besselReducedSeries (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesTerm m y k


/-- Set of positive real zeros of `Complex.besselJ n`. -/
def positiveBesselZeros (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ Complex.besselJ (n : ℂ) (x : ℂ) = 0}

/-- First positive zero $j_{0,1}$ of Mathlib's `Complex.besselJ 0`. -/
def firstZeroBesselJ0 : ℝ :=
  sInf (positiveBesselZeros 0)

/-- First positive zero $j_{1,1}$ of Mathlib's `Complex.besselJ 1`. -/
def firstZeroBesselJ1 : ℝ :=
  sInf (positiveBesselZeros 1)

/-- The Ashbaugh–Benguria constant $K = (j_{1,1} / j_{0,1})^2$. -/
def ashbaughBenguriaConstant : ℝ :=
  (firstZeroBesselJ1 / firstZeroBesselJ0) ^ 2

end

end TruthMines.DirichletEigenvalueRatioBounds
