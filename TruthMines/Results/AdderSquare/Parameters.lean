module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.LinearCombination

/-!
# Conjugate exponents and the choice of phase
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

/-- b is the Rényi order minus one. -/
structure Param where
  b : ℝ
  pos : 0 < b
  le : b ≤ 1

namespace Param

variable (v : Param)

def a := 1 + v.b
def q := (1 + v.b) / v.b
def t := (2 : ℝ) ^ v.b
def c := v.t⁻¹
def r := √(v.t ^ 2 - 1)
def s := v.c * v.r

theorem a_gt : 1 < v.a := lt_add_of_pos_right _ v.pos
theorem a_pos : 0 < v.a := zero_lt_one.trans v.a_gt
theorem a_le : v.a ≤ 2 := by unfold a; linarith [v.le]

theorem q_ge : 2 ≤ v.q := (le_div_iff₀ v.pos).mpr (by linarith [v.le])
theorem q_pos : 0 < v.q := by linarith [v.q_ge]

theorem q_sub : (v.q - 1) * v.b = 1 := by
  rw [q, sub_mul, div_mul_cancel₀ _ v.pos.ne']
  ring

theorem holder : HolderConjugate v.a v.q := by
  have he : v.q = conjExponent v.a := by simp [conjExponent, a, q]
  rw [he]
  exact .conjExponent v.a_gt

theorem t_gt : 1 < v.t := Real.one_lt_rpow (by norm_num) v.pos
theorem t_pos : 0 < v.t := zero_lt_one.trans v.t_gt
theorem t_le : v.t ≤ 2 := by
  simpa [t] using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) v.le

theorem c_pos : 0 < v.c := inv_pos.mpr v.t_pos
theorem c_lt : v.c < 1 := inv_lt_one_of_one_lt₀ v.t_gt
theorem tc : v.t * v.c = 1 := mul_inv_cancel₀ v.t_pos.ne'

theorem t_power : v.t ^ v.q = 2 * v.t := by
  have h : v.b * v.q = 1 + v.b := by linarith [v.q_sub]
  rw [t, ← rpow_mul (by norm_num), h, rpow_add (by norm_num), rpow_one]

theorem c_power : v.c ^ v.q = v.c / 2 := by
  rw [c, inv_rpow v.t_pos.le, t_power]
  ring

theorem r_pos : 0 < v.r := sqrt_pos.mpr (by nlinarith [v.t_gt])
theorem r_sq : v.r ^ 2 = v.t ^ 2 - 1 := sq_sqrt (by nlinarith [v.t_gt])

theorem unit : v.c ^ 2 + v.s ^ 2 = 1 := by
  rw [s, mul_pow, r_sq, pow_two v.t]
  linear_combination (v.c * v.t + 1) * v.tc

end Param

end TruthMines.Results.AdderSquare
