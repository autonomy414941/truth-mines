module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Reduced Real Half-Integer Bessel Power-Series Definitions

Shared definitions extracted from `BesselZeroRatio3D.lean` for reuse in
`TruthMines.Results.ThreeDimDirichletEigenvalueRatios.BesselZeroRatio3D` and
`TruthMines.Results.PPWEigenvalueSumConjecture3D.Statement.Certificate`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

/-- Unsigned `k`-th term `4^(k + m + 1) * (k + m + 1)! * y^k / (k! * (2(k + m + 1))!)`
of the reduced half-integer Bessel power series at `y = (x / 2)^2`. -/
def besselHalfAbsTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (4 : ℝ) ^ (k + m + 1) * (((k + m + 1).factorial : ℕ) : ℝ) * y ^ k /
    (((k.factorial : ℕ) : ℝ) * (((2 * (k + m + 1)).factorial : ℕ) : ℝ))

/-- Signed `k`-th term `(-1)^k * besselHalfAbsTerm m y k`. -/
def besselHalfSeriesTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * besselHalfAbsTerm m y k

/-- Reduced real half-integer Bessel power series `∑' k, besselHalfSeriesTerm m y k`. -/
def besselHalfReducedSeries (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, besselHalfSeriesTerm m y k


/-- Set of positive real zeros of Mathlib's `Complex.besselJ ν`. -/
def positiveBesselZerosComplex (ν : ℂ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ Complex.besselJ ν (x : ℂ) = 0}

/-- First positive zero $j_{1/2, 1}$ of Mathlib's `Complex.besselJ (1 / 2)`. -/
def firstZeroBesselJ1Over2 : ℝ :=
  sInf (positiveBesselZerosComplex (1 / 2))

/-- First positive zero $j_{3/2, 1}$ of Mathlib's `Complex.besselJ (3 / 2)`. -/
def firstZeroBesselJ3Over2 : ℝ :=
  sInf (positiveBesselZerosComplex (3 / 2))

/-- The three-dimensional Ashbaugh–Benguria constant $K_3 = (j_{3/2, 1} / j_{1/2, 1})^2$. -/
def ashbaughBenguriaConstant3D : ℝ :=
  (firstZeroBesselJ3Over2 / firstZeroBesselJ1Over2) ^ 2

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
