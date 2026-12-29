module

public import TruthMines.Results.AdderSquare.Signs

/-!
# The tangent needed when the transverse component is larger
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

namespace Param

variable (v : Param)

def D := (v.r ^ 2)⁻¹

theorem D_pos : 0 < v.D := inv_pos.mpr (sq_pos_of_pos v.r_pos)

private theorem D_third : 1/3 ≤ v.D := by
  have ht := v.t_le
  have hp := v.t_pos
  rw [D, ← one_div]
  exact one_div_le_one_div_of_le (sq_pos_of_pos v.r_pos) (by rw [v.r_sq]; nlinarith)

theorem D_bound : 1 + 11/8 * (v.q-2) ≤ (v.t+1) * v.D := by
  have he : (v.t+1) * v.D * (v.t-1) = 1 := by
    rw [mul_right_comm, show (v.t+1)*(v.t-1) = v.r^2 by rw [v.r_sq]; ring]
    exact mul_inv_cancel₀ (sq_pos_of_pos v.r_pos).ne'
  apply le_of_mul_le_mul_right _ (sub_pos.mpr v.t_gt)
  exact v.sharp.trans_eq he.symm

theorem basic_scale : (v.q-1) * v.r^2 ≤ v.t+1 := by
  have hh : v.q-1 ≤ (v.t+1) * v.D := by linarith [v.D_bound, v.q_ge]
  rwa [D, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos v.r_pos)] at hh

private theorem left_end (hu : v.q ≤ 3) :
    1 ≤ (v.t+1) * ((1+v.D)^(v.q/2) - v.q/2 * (1+v.D)^(v.q/2-1)) := by
  let δ := v.q/2 - 1
  have hd : 0 ≤ δ := by unfold δ; linarith [v.q_ge]
  have hu' : δ ≤ 1/2 := by unfold δ; linarith
  have hD := v.D_pos
  have hl : 2/7 ≤ log (1+v.D) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 4/3) (by linarith [v.D_third]))
    rw [log_div (by norm_num) (by norm_num), log_four_eq]
    linarith [log_two_gt_d9, log_three_lt_d9]
  have h1 : 1 + 2/7 * δ ≤ (1+v.D)^δ := by
    rw [rpow_def_of_pos (by positivity)]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hl hd]) (add_one_le_exp _)
  have h2 : 1 - δ/4 ≤ (v.t+1)*(v.D-δ) := by
    have hh := v.D_bound
    unfold δ at *
    linarith only [hh, mul_le_mul_of_nonneg_right v.t_le hd]
  have h3 := mul_le_mul h2 h1 (by positivity) (show 0 ≤ (v.t+1)*(v.D-δ) by linarith)
  have h4 : 1 ≤ (1-δ/4)*(1+2/7*δ) := by nlinarith
  refine (h4.trans h3).trans_eq ?_
  have he : (1+v.D)^(v.q/2) = (1+v.D)^δ * (1+v.D) := by
    rw [← rpow_add_one (by positivity), show δ+1 = v.q/2 by unfold δ; ring]
  rw [he]
  unfold δ
  ring

private theorem right_end :
    v.t + 1 + v.q*(v.q-1)/2 ≤ (v.t+1) * (1+v.D)^(v.q/2) := by
  have ht := v.t_pos
  have hd := v.D_pos
  have h := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add
    (show -1 ≤ v.D by linarith) (show 1 ≤ v.q/2 by linarith [v.q_ge]))
    (show 0 ≤ v.t+1 by positivity)
  have hu : v.q-1 ≤ (v.t+1) * v.D := by linarith [v.D_bound, v.q_ge]
  linarith only [h, mul_le_mul_of_nonneg_left hu v.q_pos.le]

theorem tangent_power {x y m : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 1 ≤ m) :
    x^m + m * x^(m-1) * (y-x) ≤ y^m := by
  have he : -1 ≤ (y-x)/x := (le_div_iff₀ hx).mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_right (one_add_mul_self_le_rpow_one_add he hm)
    (rpow_nonneg hx.le m)
  rw [← mul_rpow (by linarith : 0 ≤ 1+(y-x)/x) hx.le,
    show (1+(y-x)/x)*x = y by field_simp; ring] at hh
  rw [rpow_sub_one hx.ne']
  exact Eq.trans_le (by ring) hh

theorem tangent_bound (hu : v.q ≤ 3) {w : ℝ} (hw : 0 ≤ w) (hle : w ≤ 1) :
    v.t * w + (1 + v.q*(v.q-1)/2 * w) ≤ (v.t+1) * (w+v.D)^(v.q/2) := by
  have hd := v.D_pos
  have ht := v.t_pos
  have he := mul_le_mul_of_nonneg_left (tangent_power
    (show 0 < 1+v.D by positivity) (show 0 ≤ w+v.D by positivity)
    (show 1 ≤ v.q/2 by linarith [v.q_ge])) (show 0 ≤ v.t+1 by positivity)
  linarith only [he, mul_le_mul_of_nonneg_left (v.left_end hu) (sub_nonneg.mpr hle),
    mul_le_mul_of_nonneg_left v.right_end hw]

end Param

end TruthMines.Results.AdderSquare
