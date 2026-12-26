module

public import TruthMines.Results.AdderSquare.Rows

/-!
# Phase parameters for three summands
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

/-- The order a and its conjugate exponent q are shared with the two-copy problem. -/
abbrev Index := AdderSquare.Param

namespace Index

variable (v : Index)

def tau := (3 : ℝ)^v.b
def Z := 2+6*v.tau
def m := 8/v.Z
def bound := v.m * v.Z^v.q⁻¹

theorem tau_gt : 1 < v.tau := one_lt_rpow (by norm_num) v.pos
theorem tau_pos : 0 < v.tau := zero_lt_one.trans v.tau_gt
theorem tau_le : v.tau ≤ 3 := by
  simpa [tau] using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num) v.le

theorem tau_power : v.tau^v.q = 3*v.tau := by
  rw [tau, ← rpow_mul (by norm_num), show v.b*v.q = 1+v.b by linarith [v.q_sub],
    rpow_add (by norm_num), rpow_one]

theorem tau_prev : v.tau^(v.q-1) = 3 := by
  rw [tau, ← rpow_mul (by norm_num), mul_comm v.b, v.q_sub, rpow_one]

theorem Z_pos : 0 < v.Z := by have := v.tau_pos; unfold Z; positivity
theorem m_pos : 0 < v.m := div_pos (by norm_num) v.Z_pos
theorem bound_pos : 0 < v.bound := mul_pos v.m_pos (rpow_pos_of_pos v.Z_pos _)

theorem b_upper {k : ℝ} (hk : k+1 ≤ v.q) : k*v.b ≤ 1 := by
  linarith only [v.q_sub, mul_le_mul_of_nonneg_right hk v.pos.le]

/-- Probability of the two outer digits under the normalized powers of the fair sum. -/
def outer := 1/(1+3*v.tau)
def radius := √((v.tau-1)/(1+3*v.tau))
def extreme := (2*v.tau+1)*v.radius

theorem outer_pos : 0 < v.outer := by have := v.tau_pos; unfold outer; positivity
theorem outer_le : v.outer ≤ 1/4 := by
  have := v.tau_gt
  rw [outer, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem radius_pos : 0 < v.radius := by
  have := v.tau_pos
  exact sqrt_pos.mpr (div_pos (sub_pos.mpr v.tau_gt) (by positivity))

theorem radius_sq : v.radius^2 = (v.tau-1)/(1+3*v.tau) := by
  have := v.tau_pos
  exact sq_sqrt (div_nonneg (sub_pos.mpr v.tau_gt).le (by positivity))

theorem radius_le : v.radius ≤ v.extreme := by
  unfold extreme
  nlinarith [v.tau_pos, v.radius_pos]

/-- For q ≤ 3 we mix a real evaluation and two conjugate evaluations. -/
def alpha := 2*(v.tau+1)/(1+3*v.tau)
def delta := 2*(v.tau-1)/(1+v.tau)

theorem alpha_pos : 0 < v.alpha := by have := v.tau_pos; unfold alpha; positivity
theorem alpha_le : v.alpha ≤ 1 := by
  have := v.tau_gt
  rw [alpha, div_le_one (by linarith)]
  linarith

theorem delta_pos : 0 < v.delta := by
  have := v.tau_gt
  exact div_pos (by linarith) (by linarith)

theorem delta_le : v.delta ≤ 1 := by
  have := v.tau_pos
  rw [delta, div_le_one (by positivity)]
  linarith [v.tau_le]

theorem balance : v.alpha*v.delta = 4*(1-v.alpha) := by
  have := v.tau_pos
  unfold alpha delta
  field_simp
  ring

theorem center : v.alpha * (1+v.delta/4) = 1 := by linarith [v.balance]

theorem left : v.alpha * (1-v.delta/2) = v.m := by
  have := v.tau_pos
  unfold m Z alpha delta
  field_simp
  ring

theorem ratio : 1 + v.delta/2 = v.tau * (1-v.delta/2) := by
  have := v.tau_pos
  unfold delta
  field_simp
  ring

end Index

end TruthMines.Results.AdderCube
