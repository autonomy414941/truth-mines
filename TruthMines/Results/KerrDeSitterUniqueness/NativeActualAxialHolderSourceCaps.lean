/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLiftedSmoothPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialValueCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityMorrey
import Mathlib.Tactic

/-! Actual ordinary flat moment bookkeeping and the positive
density quotient estimate needed for Theorem E. No field moment
or kinetic bound is inferred by these algebraic consumers. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem FlatLpMomentBound.of_nonnegative_lintegral {f:Euclidean 2→ℝ}{p N:ℝ}
    (hp:0<p)(hN:0≤N)(hf:Measurable f)(hf0:∀z,0≤f z)
    (h:(∫⁻ z,ENNReal.ofReal (f z)^p)≤ENNReal.ofReal N):
    FlatLpMomentBound f p N:=by
  have hE:(fun z=>ENNReal.ofReal (f z)^p)=fun z=>ENNReal.ofReal (|f z|^p):=by
    funext z
    rw [abs_of_nonneg (hf0 z),ENNReal.ofReal_rpow_of_nonneg (hf0 z) hp.le]
  rw [hE] at h
  have hfAbs:Measurable (fun z=>|f z|):=by simpa only [Real.norm_eq_abs] using hf.norm
  have hi:Integrable (fun z=>|f z|^p):=⟨(hfAbs.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _)).2
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hf,?_,?_⟩
  · apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    simpa only [Real.norm_eq_abs] using hi
  · rw [←ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hN).mp h

theorem FlatLpMomentBound.const_mul {f:Euclidean 2→ℝ}{p N c:ℝ}
    (_hp:0<p)(hc:0≤c)(h:FlatLpMomentBound f p N):
    FlatLpMomentBound (fun z=>c*f z) p (c^p*N):=by
  have hf:MemLp (fun z=>c*f z) (ENNReal.ofReal p) volume:=h.2.1.const_mul c
  refine ⟨measurable_const.mul h.1,hf,?_⟩
  simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2.2 (Real.rpow_nonneg hc _)

theorem FlatLpMomentBound.add_of_nonnegative {f g:Euclidean 2→ℝ}{p N M:ℝ}
    (hp:0<p)(hf0:∀z,0≤f z)(hg0:∀z,0≤g z)
    (hf:FlatLpMomentBound f p N)(hg:FlatLpMomentBound g p M):
    FlatLpMomentBound (fun z=>f z+g z) p ((2:ℝ)^p*(N+M)):=by
  have hfi:Integrable (fun z=>|f z|^p):=by
    have H:=(integrable_norm_rpow_iff hf.1.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr hf.2.1
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using H
  have hgi:Integrable (fun z=>|g z|^p):=by
    have H:=(integrable_norm_rpow_iff hg.1.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr hg.2.1
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using H
  have hdom(z:Euclidean 2):|f z+g z|^p≤(2:ℝ)^p*(|f z|^p+|g z|^p):=by
    rw [abs_of_nonneg (hf0 z),abs_of_nonneg (hg0 z),abs_of_nonneg (add_nonneg (hf0 z) (hg0 z))]
    have H:f z+g z≤2*max (f z) (g z):=by linarith [le_max_left (f z) (g z),le_max_right (f z) (g z)]
    have hmax:(max (f z) (g z))^p≤(f z)^p+(g z)^p:=by
      rcases le_total (f z) (g z) with h|h
      · rw [max_eq_right h];exact le_add_of_nonneg_left (Real.rpow_nonneg (hf0 z) _)
      · rw [max_eq_left h];exact le_add_of_nonneg_right (Real.rpow_nonneg (hg0 z) _)
    calc
      _≤(2*max (f z) (g z))^p:=Real.rpow_le_rpow (add_nonneg (hf0 z) (hg0 z)) H hp.le
      _=(2:ℝ)^p*(max (f z) (g z))^p:=Real.mul_rpow (by norm_num) ((hf0 z).trans (le_max_left _ _))
      _≤_:=mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)
  have hi:Integrable (fun z=>|f z+g z|^p):=by
    have hAbs:Measurable (fun z=>|f z+g z|):=by
      simpa only [Real.norm_eq_abs,Pi.add_apply] using (hf.1.add hg.1).norm
    refine ((hfi.add hgi).const_mul ((2:ℝ)^p)).mono'
      ((hAbs.pow_const _).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hdom z
  refine ⟨hf.1.add hg.1,?_,?_⟩
  · apply (integrable_norm_rpow_iff (hf.1.add hg.1).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact hi
  · have H:=integral_mono hi ((hfi.add hgi).const_mul ((2:ℝ)^p)) hdom
    change (∫z,|f z+g z|^p)≤∫z,(2:ℝ)^p*(|f z|^p+|g z|^p) at H
    rw [integral_const_mul,integral_add hfi hgi] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add hf.2.2 hg.2.2) (Real.rpow_nonneg (by norm_num) _))

theorem FlatLpMomentBound.ball_indicator {p R:ℝ}(hp:0<p):
    FlatLpMomentBound ((ball (0:Euclidean 2) R).indicator (fun _=>(1:ℝ))) p
      ((volume:Measure (Euclidean 2)).real (ball 0 R)):=by
  let v:Euclidean 2→ℝ:=(ball (0:Euclidean 2) R).indicator fun _=>1
  have hv:Measurable v:=measurable_const.indicator measurableSet_ball
  have E:(fun y=>|v y|^p)=v:=by
    funext y
    by_cases hy:y∈ball (0:Euclidean 2) R <;> simp [v,hy,Real.zero_rpow hp.ne']
  have hi:Integrable (fun y=>|v y|^p):=by
    rw [E]
    exact (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  refine ⟨hv,?_,?_⟩
  · apply (integrable_norm_rpow_iff hv.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact hi
  · rw [E,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]

/-- The logarithmic density Holder bound transfers to its genuine
positive value after the Harnack scale is fixed. -/
theorem positive_sub_le_log_sub {a b H:ℝ}(ha:0<a)(hb:0<b)(haH:a≤H)(hbH:b≤H):
    |a-b|≤H*|Real.log a-Real.log b|:=by
  have hH:0<H:=ha.trans_le haH
  have hax:Real.log a∈Iic (Real.log H):=(Real.log_le_log ha haH)
  have hbx:Real.log b∈Iic (Real.log H):=(Real.log_le_log hb hbH)
  have H':‖Real.exp (Real.log a)-Real.exp (Real.log b)‖≤
      H*‖Real.log a-Real.log b‖:=
    (convex_Iic (Real.log H)).norm_image_sub_le_of_norm_deriv_le
      (f:=Real.exp) (C:=H)
      (fun _ _=>Real.differentiableAt_exp)
      (fun z hz=>by
        rw [Real.deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le,←Real.exp_log hH]
        exact Real.exp_le_exp.mpr hz) hbx hax
  simpa only [Real.exp_log ha,Real.exp_log hb,Real.norm_eq_abs] using H'

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
