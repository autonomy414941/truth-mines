module

public import TruthMines.Results.RingSpinHolonomy.Covariance
import Mathlib.Tactic.FinCases

/-! The curvature and Hessian normal forms transform under the two axial planes. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ}

theorem match_first (p : Test n) : Matching halfFirst p p := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [halfFirst, column, skew, diagRic]

theorem match_second (p : Test n) : Matching halfSecond p p := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [halfSecond, column, skew, diagRic]

theorem match_turn (p : Test n) : Matching quarterFirst p p := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterFirst, column, skew, diagRic]

theorem match_swap (n : ℕ) (d : Data) : Matching exchange (bare n d) (bare n (swapData d)) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [exchange, column, skew, diagRic, bare, swapData]

theorem match_flip (n : ℕ) (d : Data) : Matching bothReflections (bare n d) (bare n (flipData d)) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bothReflections, column, skew, diagRic, bare, flipData]

end TruthMines.Results.RingSpinHolonomy
