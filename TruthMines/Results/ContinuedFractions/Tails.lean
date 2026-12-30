module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Tails
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import Mathlib.Tactic.Ring

/-! # Curve-period preservation along continued-fraction tails -/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions Core.NumberTheory.Transcendence.CurvePeriods

namespace Expansion
variable {d : ℕ → ℤ} {x : ℕ → ℝ} (hx : TruthMines.Core.NumberTheory.ContinuedFractions.Expansion d x)
include hx

theorem period (h : x 0 ∈ PeriodReal) (i : ℕ) : x i ∈ PeriodReal := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have he : x (i+1) = (x i)⁻¹ - d i := by
      rw [inv_eq_of_mul_eq_one_right (hx.step i)]
      ring
    rw [he]
    exact sub_mem (inv_mem ih) (intCast_mem _ _)

end Expansion
end TruthMines.ContinuedFractions
