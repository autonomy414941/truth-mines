/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitFarBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatKernelHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # From the actual meridional coarea majorant to flat convolution

The two signed/radial meridional coordinates are packed by the existing
Lebesgue-measure-preserving Euclidean chart. The infinite value at the
coincident meridional orbit is removed only by null-singleton equality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem meridionalDistance_eq_norm (a b r t:ℝ):
    meridionalDistance a b r t=‖microscopicEuclidean (a,b)-microscopicEuclidean (r,t)‖:=by
  unfold meridionalDistance
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean,Real.norm_eq_abs,sq_abs]

/-- The actual coarea majorant integrated on the full flat plane is
identically the corresponding packed Euclidean integral. -/
theorem orbitPotentialMajorant_packed_integral (m k:ℕ)(C R a b:ℝ)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ r:ℝ,∫⁻ t:ℝ,orbitPotentialMajorant m k C R (meridionalDistance a b r t)*
      f (microscopicEuclidean (r,t)))=
      ∫⁻ y:Euclidean 2,orbitPotentialMajorant m k C R (‖microscopicEuclidean (a,b)-y‖)*f y:=by
  let F:=fun y:Euclidean 2=>orbitPotentialMajorant m k C R (‖microscopicEuclidean (a,b)-y‖)*f y
  have hm:Measurable F:=
    ((orbitPotentialMajorant_measurable m k C R).comp
      (continuous_const.sub continuous_id).norm.measurable).mul hf
  have H:=microscopicMeasureEquiv_preserving.lintegral_comp hm
  change (∫⁻ w:ℝ×ℝ,F (microscopicEuclidean w))=∫⁻ y,F y at H
  have hFm:Measurable (fun w:ℝ×ℝ=>F (microscopicEuclidean w)):=hm.comp microscopicMeasureEquiv.measurable
  rw [Measure.volume_eq_prod,lintegral_prod _ hFm.aemeasurable] at H
  simpa only [F,meridionalDistance_eq_norm] using H

theorem orbitPotentialMajorant_log_le (m:ℕ){C R:ℝ}(hC:0≤C)(x:Euclidean 2)(hx:x≠0):
    orbitPotentialMajorant m 0 C R ‖x‖≤
      ENNReal.ofReal (C*(1+m))*ENNReal.ofReal (flatLogKernel R x):=by
  by_cases h:‖x‖<R
  · have h0:0<‖x‖:=norm_pos_iff.mpr hx
    have hs:1≤R/‖x‖:=(le_div_iff₀ h0).2 (by simpa only [one_mul] using h.le)
    have hl:0≤Real.log (R/‖x‖):=Real.log_nonneg hs
    unfold orbitPotentialMajorant flatLogKernel
    rw [ite_eq_right (not_le.mpr h),ite_eq_right h0.ne',ite_eq_left rfl,
      indicator_of_mem (show ‖x‖∈Ioo 0 R from ⟨h0,h⟩),
      ←ENNReal.ofReal_mul (mul_nonneg hC (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤C*((1+(m:ℝ))*(1+Real.log (R/‖x‖))):=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (Nat.cast_nonneg m) hl]) hC
      _=_:=by ring
  · unfold orbitPotentialMajorant
    rw [ite_eq_left (le_of_not_gt h)]
    exact zero_le

theorem orbitPotentialMajorant_inverse_le (m:ℕ){C R:ℝ}(hC:0≤C)(x:Euclidean 2)(hx:x≠0):
    orbitPotentialMajorant m 1 C R ‖x‖≤
      ENNReal.ofReal (C*(2+m))*ENNReal.ofReal (radialPower (Ioo 0 R) (-1) x):=by
  by_cases h:‖x‖<R
  · have h0:0<‖x‖:=norm_pos_iff.mpr hx
    unfold orbitPotentialMajorant radialPower
    rw [ite_eq_right (not_le.mpr h),ite_eq_right h0.ne',ite_eq_right (by decide : (1:ℕ)≠0),
      indicator_of_mem (show ‖x‖∈Ioo 0 R from ⟨h0,h⟩),
      ←ENNReal.ofReal_mul (mul_nonneg hC (by positivity)),
      Real.rpow_neg (norm_nonneg _),Real.rpow_one]
    norm_num; ring_nf; exact le_rfl
  · unfold orbitPotentialMajorant
    rw [ite_eq_left (le_of_not_gt h)]
    exact zero_le

theorem orbitPotentialMajorant_critical_convolution (m:ℕ){C R:ℝ}(hC:0≤C)(a b:ℝ)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ r:ℝ,∫⁻ t:ℝ,orbitPotentialMajorant m 0 C R (meridionalDistance a b r t)*
      f (microscopicEuclidean (r,t)))≤
    ENNReal.ofReal (C*(1+m))*positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (flatLogKernel R y)) (microscopicEuclidean (a,b)):=by
  rw [orbitPotentialMajorant_packed_integral m 0 C R a b hf]
  unfold positiveEuclideanConvolution
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure (Euclidean 2)).ae_ne (microscopicEuclidean (a,b))] with y hy
  have hd:microscopicEuclidean (a,b)-y≠0:=sub_ne_zero.mpr hy.symm
  calc _≤(ENNReal.ofReal (C*(1+m))*ENNReal.ofReal (flatLogKernel R (microscopicEuclidean (a,b)-y)))*f y:=
      by gcongr;exact orbitPotentialMajorant_log_le m hC _ hd
    _=_:=by ac_rfl

theorem orbitPotentialMajorant_inverse_convolution (m:ℕ){C R:ℝ}(hC:0≤C)(a b:ℝ)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ r:ℝ,∫⁻ t:ℝ,orbitPotentialMajorant m 1 C R (meridionalDistance a b r t)*
      f (microscopicEuclidean (r,t)))≤
    ENNReal.ofReal (C*(2+m))*positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 R) (-1) y)) (microscopicEuclidean (a,b)):=by
  rw [orbitPotentialMajorant_packed_integral m 1 C R a b hf]
  unfold positiveEuclideanConvolution
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure (Euclidean 2)).ae_ne (microscopicEuclidean (a,b))] with y hy
  have hd:microscopicEuclidean (a,b)-y≠0:=sub_ne_zero.mpr hy.symm
  calc _≤(ENNReal.ofReal (C*(2+m))*ENNReal.ofReal
      (radialPower (Ioo 0 R) (-1) (microscopicEuclidean (a,b)-y)))*f y:=
      by gcongr;exact orbitPotentialMajorant_inverse_le m hC _ hd
    _=_:=by ac_rfl

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
