module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedFourIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Monotonicity-free endpoint comparison for the positive density.
The exact Wronskian proof also applies when the density has interior
critical points; no increasing-density assumption is made. -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem duhamel_endpoint {w r:ℝ}(w0:0<w)(r0:0<r)(wr:(w*r)^2≤2)
    {f:ℝ→ℝ}(f0:f 0=0)(f1:deriv f 0=0)(freg:∀t∈Icc 0 r,ContDiffAt ℝ 2 f t)
    (fnon:0≤f r)(ode:∀t∈Icc 0 r,0≤deriv (deriv f) t+w^2*f t):
    (1-(w*r)^2/2)*f r≤r*deriv f r:=by
  let G:=fun t=>Real.sin (w*t)*deriv f t-w*Real.cos (w*t)*f t
  have dG(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt G (Real.sin (w*t)*(deriv (deriv f) t+w^2*f t)) t:=by
    have arg:HasDerivAt (fun u:ℝ=>w*u) w t:=by simpa using (hasDerivAt_id t).const_mul w
    have a:= (Real.hasDerivAt_sin (w*t)).comp t arg
    have b:= ((Real.hasDerivAt_cos (w*t)).comp t arg).const_mul w
    have df:HasDerivAt f (deriv f t) t:=(freg t ht).differentiableAt (by norm_num) |>.hasDerivAt
    have df':HasDerivAt (deriv f) (deriv (deriv f) t) t:=
      ((freg t ht).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num) |>.hasDerivAt
    convert (a.mul df').sub (b.mul df) using 1
    · funext z;simp [G,Function.comp_def]
    · simp only [Pi.mul_apply,Function.comp_apply];ring
  have z0:0<w*r:=mul_pos w0 r0
  have zp:w*r<Real.pi:=by
    nlinarith only [wr,Real.pi_pos,Real.pi_gt_three,mul_pos (show 0<3+Real.pi by positivity) (sub_pos.mpr Real.pi_gt_three),z0]
  have Gc:ContinuousOn G (Icc 0 r):=fun t ht=>(dG t ht).continuousAt.continuousWithinAt
  have mono:MonotoneOn G (Icc 0 r):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) Gc
    · intro t ht
      rw [interior_Icc] at ht
      exact (dG t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(dG t (Ioo_subset_Icc_self ht)).deriv]
      have s0:0≤w*t:=mul_nonneg w0.le ht.1.le
      have sπ:w*t≤Real.pi:=(mul_le_mul_of_nonneg_left ht.2.le w0.le).trans zp.le
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi s0 sπ) (ode t (Ioo_subset_Icc_self ht))
  have E:=mono (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,r0.le⟩) (show r∈Icc 0 r from ⟨r0.le,le_rfl⟩) r0.le
  have G0:G 0=0:=by simp [G,f0,f1]
  rw [G0] at E
  have positive:0<Real.sin (w*r):=Real.sin_pos_of_pos_of_lt_pi z0 zp
  have C:0≤1-(w*r)^2/2:=by linarith only [wr]
  have cos: (1-(w*r)^2/2)*Real.sin (w*r)≤(w*r)*Real.cos (w*r):=
    (mul_le_mul_of_nonneg_left (Real.sin_le z0.le) C).trans
      (by rw [mul_comm (1-(w*r)^2/2)];exact mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos z0.le)
  have X:=mul_le_mul_of_nonneg_right cos fnon
  have Z:=mul_nonneg E r0.le
  apply (le_of_mul_le_mul_left · positive)
  dsimp only [G] at Z
  nlinarith only [X,Z]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
