module

public import TruthMines.Results.PositiveTwists.Small
public import TruthMines.Results.PositiveTwists.Phase

/-! # A common logarithm branch for the rational and reflected terms -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


theorem branch_re {w : ℂ} (h : ‖w‖ ≤ 9/10) : 1/10 ≤ (1+w).re := by
  rw [add_re, one_re]
  linarith [neg_le_abs w.re, abs_re_le_norm w]

theorem branch {w : ℂ} (h : ‖w‖ ≤ 9/10) : 1 + w ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by linarith [branch_re h]))

theorem branch_conj {w : ℂ} (h : ‖w‖ ≤ 9/10) : log (1 + conj w) = conj (log (1+w)) := by
  rw [← map_one (starRingEnd ℂ), ← map_add, map_one]
  exact log_conj _ (fun he => (arg_eq_pi_iff.mp he).1.not_ge (by linarith [branch_re h]))

theorem log_distance {x y : ℂ} (hx : ‖x‖ ≤ 9/10) (hy : ‖y‖ ≤ 9/10) :
    ‖log (1+x) - log (1+y)‖ ≤ 10 * ‖x - y‖ := by
  have hav (w : ℂ) (hw : w ∈ {v : ℂ | 1/10 ≤ v.re}) : w ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0 : ℝ) < 1/10).trans_le hw))
  have hd (w : ℂ) (hw : w ∈ {v : ℂ | 1/10 ≤ v.re}) : ‖deriv log w‖ ≤ 10 := by
    rw [deriv_log (hav w hw), norm_inv]
    have he := (show 1/10 ≤ w.re from hw).trans (le_abs_self _ |>.trans (abs_re_le_norm _))
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    linarith
  simpa only [add_sub_add_left_eq_sub] using
    (convex_halfSpace_re_ge (1/10)).norm_image_sub_le_of_norm_deriv_le
      (fun x h => differentiableAt_log (hav x h)) hd (branch_re hy) (branch_re hx)

theorem log_short {x : ℂ} (hx : ‖x‖ ≤ 9/10) : ‖log (1+x)‖ ≤ 10 * ‖x‖ := by
  simpa using log_distance hx (y := 0) (by norm_num)

theorem axis_dist {z : ℂ} (hx : 1/9 ≤ z.re) : 1/9 ≤ ‖z‖ :=
  hx.trans ((le_abs_self _).trans (abs_re_le_norm _))

theorem axis_ne {z : ℂ} (hx : 1/9 ≤ z.re) : z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/9).trans_le (axis_dist hx))

theorem shift_short {u : ℝ} (hu : |u| ≤ 1/100) {z : ℂ} (hx : 1/9 ≤ z.re) :
    ‖(u:ℂ) / z^2‖ ≤ 9/10 := by
  rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr (axis_ne hx)) 2)]
  nlinarith [axis_dist hx]

theorem shift_decay {u : ℝ} {z : ℂ} (hx : 1/9 ≤ z.re) :
    ‖(u:ℂ) / z^2‖ ≤ 162 * |u| / (1+|z.im|)^2 := by
  rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs]
  have h : (1+|z.im|)^2 ≤ 162 * ‖z‖^2 := by
    rw [Complex.sq_norm, normSq_apply]
    nlinarith [sq_nonneg (1-|z.im|), sq_abs z.im, sq_nonneg z.im]
  rw [div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (axis_ne hx)) 2) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg u)]

/-- The two logarithms are kept separate to control their branches. -/
def shift (u : ℝ) (z : ℂ) := log (1+(u:ℂ)/z^2)

theorem shift_bound {u : ℝ} (hu : |u| ≤ 1/100) {z : ℂ} (hx : 1/9 ≤ z.re) :
    ‖shift u z‖ ≤ 17 / (1+|z.im|)^2 := by
  apply (log_short (shift_short hu hx)).trans
  apply (mul_le_mul_of_nonneg_left (shift_decay hx) (by norm_num : (0:ℝ) ≤ 10)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem shift_diff {u : ℝ} (hu : |u| ≤ 1/100) {z : ℂ} (hx : 1/9 ≤ z.re) :
    DifferentiableAt ℂ (shift u) z := by
  unfold shift
  have hn := axis_ne hx
  exact DifferentiableAt.clog (by fun_prop (disch := aesop)) (branch (shift_short hu hx))

theorem shift_conj {u : ℝ} (hu : |u| ≤ 1/100) {z : ℂ} (hx : 1/9 ≤ z.re) :
    shift u (conj z) = conj (shift u z) := by
  simpa only [shift, map_div₀, map_pow, conj_ofReal] using branch_conj (shift_short hu hx)

theorem shift_exp {u : ℝ} (hu : |u| ≤ 1/100) {z : ℂ} (hx : 1/9 ≤ z.re) :
    exp (shift u z) = (z^2+u) / z^2 := by
  rw [shift, exp_log (slitPlane_ne_zero (branch (shift_short hu hx))), add_div,
    div_self (pow_ne_zero 2 (axis_ne hx))]

end Rows

end TruthMines.Results.PositiveTwists
