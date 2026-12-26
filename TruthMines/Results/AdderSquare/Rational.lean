module

public import TruthMines.Results.AdderSquare.Parameters
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A rational upper bound for the exponential on the unit interval
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

private def defect (x : ℝ) := (11 - 3*x) * (2:ℝ)^x - (11 + 5*x)

private def slopeDefect (x : ℝ) := ((11 - 3*x) * log 2 - 3) * (2:ℝ)^x - 5

private def curvature (x : ℝ) := ((11 - 3*x) * log 2 - 6) * log 2 * (2:ℝ)^x

private theorem diff (x : ℝ) : HasDerivAt defect (slopeDefect x) x := by
  convert ((((hasDerivAt_id' x).const_mul 3).const_sub 11).mul
    ((hasDerivAt_id' x).const_rpow (by norm_num : (0:ℝ) < 2))).sub
    (((hasDerivAt_id' x).const_mul 5).const_add 11) using 1
  · rfl
  unfold slopeDefect
  ring

private theorem diff_slope (x : ℝ) : HasDerivAt slopeDefect (curvature x) x := by
  convert ((((((hasDerivAt_id' x).const_mul 3).const_sub 11).mul_const (log 2)).sub_const 3).mul
    ((hasDerivAt_id' x).const_rpow (by norm_num : (0:ℝ) < 2))).sub_const 5 using 1
  · rfl
  unfold curvature
  ring

private def turn : ℝ := (11 * log 2 - 6) / (3 * log 2)

private theorem left : ConvexOn ℝ (Set.Iic turn) defect := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic _)
    (fun x _ ↦ (diff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (diff x).hasDerivWithinAt)
    (fun x _ ↦ (diff_slope x).hasDerivWithinAt)
  intro x hx
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have h := (le_div_iff₀ (by positivity : 0 < 3 * log 2)).mp (Set.mem_Iic.mp (interior_subset hx))
  exact mul_nonneg (mul_nonneg (by linarith) hp.le) (by positivity)

private theorem right : ConcaveOn ℝ (Set.Ici turn) defect := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (fun x _ ↦ (diff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (diff x).hasDerivWithinAt)
    (fun x _ ↦ (diff_slope x).hasDerivWithinAt)
  intro x hx
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have h := (div_le_iff₀ (by positivity : 0 < 3 * log 2)).mp (Set.mem_Ici.mp (interior_subset hx))
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le) (by positivity)

private theorem right_nonpos {x : ℝ} (hx : turn ≤ x) (hu : x ≤ 1) : defect x ≤ 0 := by
  have he : defect 1 = 0 := by norm_num [defect]
  rcases hu.eq_or_lt with h|h
  · exact h ▸ he.le
  have ht := right.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr (hx.trans hu)) h (diff 1)
  have hs : 0 ≤ slopeDefect 1 := by rw [slopeDefect, rpow_one]; linarith [log_two_gt_d9]
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), he] at ht
  linarith [mul_nonneg hs (sub_pos.mpr h).le]

theorem rational_exp {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    (11 - 3*x) * (2:ℝ)^x ≤ 11 + 5*x := by
  apply sub_nonpos.mp
  change defect x ≤ _
  rcases lt_or_ge x turn with h|h
  · have hh : turn ≤ 1 := by
      unfold turn
      rw [div_le_iff₀ (by linarith [log_two_gt_d9])]
      linarith [log_two_lt_d9]
    have ht := left.secant_mono_aux1 (Set.mem_Iic.mpr (hx.trans h).le)
      (Set.mem_Iic.mpr le_rfl) hx h
    rw [show defect 0 = 0 by norm_num [defect], mul_zero, zero_add] at ht
    exact nonpos_of_mul_nonpos_right
      (ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le)
        (right_nonpos le_rfl hh))) (sub_pos.mpr (hx.trans h))
  exact right_nonpos h hu

theorem Param.sharp (v : Param) :
    (1 + 11 / 8 * (v.q - 2)) * (v.t - 1) ≤ 1 := by
  apply le_of_mul_le_mul_right _ v.pos
  have h : (11 - 3*v.b) * v.t ≤ 11 + 5*v.b := rational_exp v.pos v.le
  linarith only [h, v.q_sub, congrArg (fun x ↦ v.t * x) v.q_sub]

end TruthMines.Results.AdderSquare
