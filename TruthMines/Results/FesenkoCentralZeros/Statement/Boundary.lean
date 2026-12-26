module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Boundary tails and the amount of correction needed at the central point
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open MeasureTheory ProbabilityTheory

/-- The two omitted integrals, expressed in log modulus and tilted
at the central point s=1. -/
def tail (μ : Measure ℝ) (s : ℂ) : ℂ :=
  complexMGF id μ (s - 1)

/-- Central derivative Hankel matrix. An exponential polynomial
costs at most the sum of the sizes of its polynomial blocks. -/
def jets (m : ℕ) (B : ℂ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ iteratedDeriv (i.val + j.val) B 1

end TruthMines.Results.FesenkoCentralZeros
