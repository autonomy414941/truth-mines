module

public import TruthMines.SevenMonodromy.Field
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The distinguished embedding of the real multiplication field

Choose the larger root of the defining equation. In this real embedding
the ternary form is Lorentzian.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

def α : ℝ := (5 + Real.sqrt 21)/2
def s : ℝ := Real.sqrt (α - 1)
def r : ℝ := Real.sqrt (α + 1)

theorem alpha_gt : 1 < α := by
  unfold α
  linarith [Real.sqrt_nonneg 21]

theorem alpha_pos : 0 < α := zero_lt_one.trans alpha_gt

theorem alpha_relation : α^2 = -1 + 5 * α := by
  unfold α
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21) / 4

theorem s_pos : 0 < s := Real.sqrt_pos_of_pos (sub_pos.mpr alpha_gt)

theorem r_pos : 0 < r := Real.sqrt_pos_of_pos (add_pos alpha_pos zero_lt_one)

theorem alpha_C : (α : ℂ)^2 = -1 + 5 * (α : ℂ) := by
  exact_mod_cast alpha_relation

theorem s_C : (s : ℂ)^2 = (α : ℂ) - 1 := by
  exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr alpha_gt.le)

theorem r_C : (r : ℂ)^2 = (α : ℂ) + 1 := by
  exact_mod_cast Real.sq_sqrt (add_nonneg alpha_pos.le zero_le_one)

theorem s_ne : (s : ℂ) ≠ 0 := by exact_mod_cast s_pos.ne'
theorem r_ne : (r : ℂ) ≠ 0 := by exact_mod_cast r_pos.ne'
theorem alpha_sub_ne : (α : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr alpha_gt).ne'

def place : E →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨(α : ℂ), by
    rw [← sq, alpha_C]
    norm_num [Algebra.smul_def]⟩

theorem place_apply (x y : ℚ) : place ⟨x,y⟩ = (x : ℂ) + (y : ℂ) * α := by
  change x • (1 : ℂ) + y • (α : ℂ) = _
  simp [Algebra.smul_def]

theorem no_relation (x y : ℚ) (h : (x : ℂ) - α * (y : ℂ) = 0) : x = 0 ∧ y = 0 := by
  have h' : place ⟨x,-y⟩ = place 0 := by
    rw [place_apply, map_zero, Rat.cast_neg, neg_mul, mul_comm (y : ℂ)]
    exact h
  have e := place.injective h'
  exact ⟨congrArg QuadraticAlgebra.re e, neg_eq_zero.mp (congrArg QuadraticAlgebra.im e)⟩

end Period

end

end TruthMines.SevenMonodromy
