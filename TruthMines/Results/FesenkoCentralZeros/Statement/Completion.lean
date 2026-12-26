module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The archimedean completion and analytic hypotheses
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField

/-- The weight relating the completed and ordinary L-functions. -/
def completionWeight (K : Type*) [Field K] [NumberField K] (A : ℝ) (s : ℂ) : ℂ :=
  (A : ℂ)^s * (Complex.Gamma s / ((2 * Real.pi : ℝ) : ℂ)^s)^(Module.finrank ℚ K)

/-- Completion on the Euler half-plane. A is the positive square root
of the conductor including the square of the field discriminant. -/
def eulerCompletion {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (A : ℝ) (s : ℂ) : ℂ :=
  completionWeight K A s * W.LSeries s

/-- The usual completed Hasse–Weil function. Only the absolute value
functional equation and boundedness on one fixed strip are needed. -/
def IsCompletion {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (A : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
  (∀ s : ℂ, 3 / 2 < s.re → F s = eulerCompletion W A s) ∧
  (∀ s, ‖F s‖ = ‖F (2 - s)‖) ∧
  (∃ B : ℝ, ∀ s : ℂ, -3 ≤ s.re → s.re ≤ 5 → ‖F s‖ ≤ B)

end TruthMines.Results.FesenkoCentralZeros
