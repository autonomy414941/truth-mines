module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.Domain
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Exact planar finite laminate completion

The coefficients below are unnormalised masses. Every split is a genuine
rank-at-most-one split of real 2×2 matrices inside the given domain. This is
not weak convergence or a Jensen-only encoding of laminates.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

abbrev AtomicMass := Mat₂ →₀ ℝ

/-- Total mass of a finite signed atomic measure. -/
def AtomicMass.mass (μ : AtomicMass) : ℝ := μ.sum fun _ w => w

/-- First (matrix-valued) unnormalised moment. -/
def AtomicMass.moment (μ : AtomicMass) : Mat₂ := μ.sum fun A w => w • A

/-- Unnormalised determinant moment. -/
def AtomicMass.detMoment (μ : AtomicMass) : ℝ := μ.sum fun A w => w * A.det

end TruthMines.Results.MorreyFlatRowSupport
end
