module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The scale of the zero count -/

@[expose] public noncomputable section

open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

/-- The scale of a zero count with both signs of the imaginary part included. -/
def scale (x : ℝ) : ℝ := x * log x

theorem scale_pos {x : ℝ} (hx : 1 < x) : 0 < scale x :=
  mul_pos (zero_lt_one.trans hx) (log_pos hx)

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop

theorem linear_small (c : ℝ) : Tendsto (fun x => x * c / scale x) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := c) |>.div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (mul_div_mul_left c (log x) hx.ne').symm

theorem affine_top {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)

theorem scale_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => scale (a * x + b) / scale x) atTop (𝓝 a) := by
  have hr : Tendsto (fun x => (a * x + b) / x) atTop (𝓝 a) := by
    have h : Tendsto (fun x : ℝ => a + b / x) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have ht := (hr.log ha.ne').div_atTop tendsto_log_atTop
  have hl := hr.mul (ht.add_const 1)
  rw [zero_add, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (affine_top ha b).eventually (eventually_gt_atTop 0)] with x hx h'
  have hx' := zero_lt_one.trans hx
  have hn := (log_pos hx).ne'
  simp only [scale, log_div h'.ne' hx'.ne']
  field_simp
  ring

/-- Rescale the argument of a logarithmic asymptotic. -/
theorem affine_limit {f : ℝ → ℝ} {d a : ℝ}
    (h : Tendsto (fun x => f x / scale x) atTop (𝓝 d)) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => f (a * x + b) / scale x) atTop (𝓝 (d * a)) := by
  refine ((h.comp (affine_top ha b)).mul (scale_affine ha b)).congr' ?_
  filter_upwards [(affine_top ha b).eventually (eventually_gt_atTop 1)] with x hx
  exact div_mul_div_cancel₀ (scale_pos hx).ne'

end TruthMines.ZetaMultiplicity
