module
public import TruthMines.Results.JointParityBarrier.Statement.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact two-coordinate lower bounds for a frustrated block. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

private theorem mixed (x y : ℂ) : |(star x * y).re| ≤ ‖x‖ * ‖y‖ := by
  simpa only [norm_mul, norm_star] using Complex.abs_re_le_norm (star x * y)

public theorem pair_bounds {p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (x y : ℂ) : 0 ≤ pairCost p q x y ∧ pairCost p q x y ≤ ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (mixed x y)
  unfold pairCost
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> constructor <;>
    linarith only [h₁,h₂,sq_nonneg (‖x‖ - ‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

public theorem root_ge : 1 ≤ Real.sqrt 2 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

public theorem root_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

public theorem root_half : (Real.sqrt 2 / 2)^2 = 1/2 := by
  rw [div_pow, root_sq]
  norm_num

private theorem major (x y : ℝ) :
    2 * x * y ≤ (Real.sqrt 2 - 1) * x^2 + (Real.sqrt 2 + 1) * y^2 := by
  have h := mul_nonneg (sub_nonneg.mpr root_ge)
    (sq_nonneg (x - (Real.sqrt 2 + 1) * y))
  linarith only [h, congrArg (fun z : ℝ => z * (Real.sqrt 2 * y^2 + y^2 - 2*x*y)) root_sq]

public theorem pair_lower {p : ℝ} (hp : p = 1 ∨ p = -1) (x y : ℂ) :
    sourceGap * (‖x‖^2 + ‖y‖^2) ≤ pairCost p (-p) x y := by
  have hm := (abs_le.mp (mixed x y)).2
  unfold sourceGap pairCost
  rcases hp with rfl|rfl
  · linarith only [major ‖x‖ ‖y‖, hm]
  · linarith only [major ‖y‖ ‖x‖, hm]

public theorem gap_pos : 0 < sourceGap := by
  unfold sourceGap
  nlinarith only [root_sq]

end
end TruthMines.Results.JointParityBarrier
