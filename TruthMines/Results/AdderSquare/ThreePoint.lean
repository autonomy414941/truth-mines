module

public import TruthMines.Results.AdderSquare.Tangent

/-!
# The sharp three-point inequality at the prescribed angle
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

namespace Param

variable (v : Param) {z : ℝ}

private theorem first_unit (hu : v.q ≤ 3) (hz : 0 ≤ z) (hle : z ≤ 1) :
    v.t + avg v.q z ≤ (v.t+1) * (1 + v.D*z^2) ^ (v.q/2) := by
  have ht := v.t_pos
  have hd := v.D_pos
  have hh : v.q-1 ≤ (v.t+1) * v.D := by linarith [v.D_bound, v.q_ge]
  have h := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add
    (show -1 ≤ v.D*z^2 by linarith [mul_nonneg hd.le (sq_nonneg z)])
    (show 1 ≤ v.q/2 by linarith [v.q_ge])) (show 0 ≤ v.t+1 by positivity)
  linarith only [h, quadratic v.q_ge hu hz hle, mul_le_mul_of_nonneg_right hh
    (mul_nonneg v.q_pos.le (sq_nonneg z))]

private theorem second_unit (hu : v.q ≤ 3) (hz : 0 ≤ z) (hle : z ≤ 1) :
    v.t*z^v.q + avg v.q z ≤ (v.t+1) * (z^2 + v.D) ^ (v.q/2) := by
  have hz' : z^v.q ≤ z^2 := by
    rcases hz.eq_or_lt with he|hp
    · simp [← he, zero_rpow v.q_pos.ne']
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge hp hle v.q_ge
  exact (add_le_add (mul_le_mul_of_nonneg_left hz' v.t_pos.le)
    (quadratic v.q_ge hu hz hle)).trans (v.tangent_bound hu (sq_nonneg _) (by nlinarith))

private theorem scaled {x S : ℝ} (hx : 0 < x) (hS : 0 ≤ S) :
    x ^ v.q * ((v.t+1) * S^(v.q/2)) = (v.t+1) * (x^2 * S)^(v.q/2) := by
  rw [mul_rpow (sq_nonneg _) hS, sq_power, abs_of_pos hx, mul_left_comm]

private theorem small_pos (hu : v.q ≤ 3) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    v.t * x^v.q + sym v.q x z ≤ (v.t+1) * (x^2 + v.D*z^2) ^ (v.q/2) := by
  have hd := v.D_pos
  rcases le_or_gt z x with hl|hl
  · rcases hx.eq_or_lt with he|hp
    · have h0 := le_antisymm (hl.trans_eq he.symm) hz
      simp [← he, h0, sym, zero_rpow v.q_pos.ne', zero_rpow
        (show v.q/2 ≠ 0 by linarith [v.q_pos])]
    have hh := mul_le_mul_of_nonneg_left (v.first_unit hu (div_nonneg hz hp.le)
      ((div_le_one hp).mpr hl)) (rpow_nonneg hp.le v.q)
    rw [v.scaled hp (by positivity), show x^2 * (1 + v.D * (z/x)^2) = x^2 + v.D*z^2 by
      field_simp] at hh
    rw [sym_scale _ hp hz hl]
    exact Eq.trans_le (by ring) hh
  · have hp := hx.trans_lt hl
    have hh := mul_le_mul_of_nonneg_left (v.second_unit hu (div_nonneg hx hp.le)
      ((div_le_one hp).mpr hl.le)) (rpow_nonneg hp.le v.q)
    rw [v.scaled hp (by positivity), show z^2 * ((x/z)^2 + v.D) = x^2 + v.D*z^2 by
      field_simp, mul_add, mul_left_comm _ v.t, ← mul_rpow hp.le (div_nonneg hx hp.le),
      mul_div_cancel₀ _ hp.ne'] at hh
    rw [sym_swap, sym_scale _ hp hx hl.le]
    exact hh

theorem three_point (x y : ℝ) :
    v.t * |x| ^ v.q + sym v.q x (v.r*y) ≤
      (v.t+1) * (x^2+y^2) ^ (v.q/2) := by
  rcases le_total v.q 3 with hl|hl
  · have hh := v.small_pos hl (abs_nonneg x) (abs_nonneg (v.r*y))
    rw [sym_abs, sq_abs, sq_abs, mul_pow, D, inv_mul_cancel_left₀ (sq_pos_of_pos v.r_pos).ne'] at hh
    exact hh
  exact v.large hl x y

/-- Dual estimate for the two real components of the phase evaluation. -/
theorem dual (x y : ℝ) :
    |v.c*x+v.s*y|^v.q + |x|^v.q + |v.c*x-v.s*y|^v.q ≤
      (1+v.c) * (x^2+y^2)^(v.q/2) := by
  have h1 := mul_le_mul_of_nonneg_left (v.three_point x y) v.c_pos.le
  rw [mul_add v.c (v.t * _), ← mul_assoc, mul_comm v.c v.t, v.tc, one_mul,
    ← mul_assoc v.c, mul_add v.c v.t 1, mul_comm v.c v.t, v.tc, mul_one, sym] at h1
  rw [s, mul_assoc v.c v.r y, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_pos v.c_pos,
    mul_rpow v.c_pos.le (abs_nonneg _), mul_rpow v.c_pos.le (abs_nonneg _), v.c_power]
  linarith only [h1]

end Param

end TruthMines.Results.AdderSquare
