/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanConvolutionYoung
import Mathlib.Tactic

/-! # Flat logarithmic and inverse-distance kernel moments

These are the actual two-dimensional kernel norms in the local
unweighted radial-lift estimates. The indicator excludes the single
null singular center, not a ball of positive measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Logarithmic near kernel with the literal Euclidean distance. -/
def flatLogKernel (R:ℝ)(x:Euclidean 2):ℝ:=
  (Ioo 0 R).indicator (fun t=>1+Real.log (R/t)) ‖x‖

theorem flatLogKernel_measurable (R:ℝ):Measurable (flatLogKernel R):=
  ((measurable_const.add (measurable_const.div measurable_id).log).indicator
    measurableSet_Ioo).comp continuous_norm.measurable

theorem flatLogKernel_nonneg (R:ℝ)(x:Euclidean 2):0≤flatLogKernel R x:=by
  unfold flatLogKernel
  by_cases hx:‖x‖∈Ioo (0:ℝ) R
  · rw [indicator_of_mem hx]
    have H:1≤R/‖x‖:=(le_div_iff₀ hx.1).2 (by simpa only [one_mul] using hx.2.le)
    linarith [Real.log_nonneg H]
  · simp [hx]

private theorem logarithm_le_power {s q:ℝ}(hs:1≤s)(hq:0<q):
    1+Real.log s≤(1+q)*s^(1/q):=by
  have hs0:0<s:=zero_lt_one.trans_le hs
  have hv:1≤s^(1/q):=Real.one_le_rpow hs (by positivity)
  have H:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (1/q))
  rw [Real.log_rpow hs0] at H
  have H' : Real.log s≤q*(s^(1/q)-1):=by
    rw [mul_comm]
    apply (div_le_iff₀ hq).1
    simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using H
  nlinarith

/-- Exact scale of the actual truncated logarithmic moment: the q-th
power integral is bounded by a constant times the two-dimensional area
scale R squared. The bound is valid for every finite q>0. -/
theorem flatLogKernel_moment {q R:ℝ}(hq:0<q)(hR:0<R):
    Integrable (fun x=>flatLogKernel R x ^ q) ∧
      (∫ x,flatLogKernel R x ^ q)≤
        (1+q)^q*euclideanSurfaceMass 2*R^2:=by
  let H:=radialPower (n:=2) (Ioo 0 R) (-1)
  have hH:=radialPower_inner (n:=2) (by norm_num) hR (b:=(-1:ℝ)) (by norm_num)
  have hH0(x:Euclidean 2):0≤H x:=radialPower_nonneg _ _ _
  let C:ℝ:=(1+q)^q*R
  have hC:0≤C:=mul_nonneg (Real.rpow_nonneg (by linarith) _) hR.le
  have hpt(x:Euclidean 2):flatLogKernel R x ^ q≤C*H x:=by
    by_cases hx:‖x‖∈Ioo (0:ℝ) R
    · have hs:1≤R/‖x‖:=(le_div_iff₀ hx.1).2 (by simpa only [one_mul] using hx.2.le)
      have H1:=logarithm_le_power hs hq
      have H2:=Real.rpow_le_rpow (flatLogKernel_nonneg R x)
        (by simpa only [flatLogKernel,indicator_of_mem hx] using H1) hq.le
      rw [Real.mul_rpow (by linarith : 0≤1+q) (Real.rpow_nonneg (by positivity) _),
        ←Real.rpow_mul (by positivity : 0≤R/‖x‖),
        one_div_mul_cancel hq.ne',Real.rpow_one] at H2
      unfold H radialPower C
      rw [indicator_of_mem hx,Real.rpow_neg (norm_nonneg _),Real.rpow_one]
      simpa only [div_eq_mul_inv,mul_assoc] using H2
    · have e0:flatLogKernel R x=0:=indicator_of_notMem hx _
      rw [e0,Real.zero_rpow hq.ne']
      exact mul_nonneg hC (hH0 x)
  have hHi:Integrable (fun x=>C*H x):=hH.1.const_mul C
  have hI:Integrable (fun x=>flatLogKernel R x^q):=by
    apply hHi.mono'
    · exact ((flatLogKernel_measurable R).pow_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (flatLogKernel_nonneg R x) _)]
        exact hpt x
  refine ⟨hI,?_⟩
  calc
    _≤∫ x,C*H x:=integral_mono hI hHi hpt
    _=C*(∫ x,H x):=integral_const_mul _ _
    _=(1+q)^q*euclideanSurfaceMass 2*R^2:=by
      change C*(∫ x:Euclidean 2,radialPower (Ioo 0 R) (-1) x)=_
      rw [hH.2]
      norm_num
      dsimp[C]
      ring

theorem flatLogKernel_memLp {q R:ℝ}(hq:0<q)(hR:0<R):
    MemLp (flatLogKernel R) (ENNReal.ofReal q) volume:=by
  apply (integrable_norm_rpow_iff (flatLogKernel_measurable R).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hq.le]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (flatLogKernel_nonneg R _)] using
    (flatLogKernel_moment hq hR).1

/-- For the true inverse-distance kernel, the flat integrability threshold
is q<2, with the exact radial moment. -/
theorem flatInverseKernel_moment {q R:ℝ}(hq:0<q)(hq2:q<2)(hR:0<R):
    MemLp (radialPower (n:=2) (Ioo 0 R) (-1)) (ENNReal.ofReal q) volume∧
      (∫x:Euclidean 2,‖radialPower (Ioo 0 R) (-1) x‖^q)=
        euclideanSurfaceMass 2*(R^(2-q)/(2-q)):=by
  have H:=radialPower_inner (n:=2) (by norm_num) hR (b:= -1*q) (by norm_num;linarith)
  obtain ⟨hLp,hE⟩:=radialPower_translated_Lq (n:=2) measurableSet_Ioo hq H.1 0
  have E:(fun y:Euclidean 2=>radialPower (Ioo 0 R) (-1) (0-y))=
    radialPower (Ioo 0 R) (-1):=by funext y;simp only [radialPower,zero_sub,norm_neg]
  rw [E] at hLp
  simp only [radialPower,zero_sub,norm_neg] at hE
  refine ⟨hLp, (show (∫ x:Euclidean 2,‖radialPower (Ioo 0 R) (-1) x‖^q)=∫x:Euclidean 2,radialPower (Ioo 0 R) (-1*q) x by
    simpa only [radialPower] using hE).trans ?_⟩
  rw [H.2]
  norm_num [sub_eq_add_neg]

theorem flatLogKernel_lintegral_moment_le {q R:ℝ}(hq:0<q)(hR:0<R):
    (∫⁻ x,(ENNReal.ofReal (flatLogKernel R x))^q)≤
      ENNReal.ofReal ((1+q)^q*euclideanSurfaceMass 2*R^2):=by
  have H:=flatLogKernel_moment hq hR
  have E(x:Euclidean 2):(ENNReal.ofReal (flatLogKernel R x))^q=ENNReal.ofReal (flatLogKernel R x^q):=
    ENNReal.ofReal_rpow_of_nonneg (flatLogKernel_nonneg R x) hq.le
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal H.1
    (Eventually.of_forall fun x=>Real.rpow_nonneg (flatLogKernel_nonneg R x) _)]
  exact ENNReal.ofReal_le_ofReal H.2

theorem flatInverseKernel_lintegral_moment {q R:ℝ}(hq:0<q)(hq2:q<2)(hR:0<R):
    (∫⁻ x:Euclidean 2,(ENNReal.ofReal (radialPower (Ioo 0 R) (-1) x))^q)=
      ENNReal.ofReal (euclideanSurfaceMass 2*(R^(2-q)/(2-q))):=by
  have H:=flatInverseKernel_moment hq hq2 hR
  have hI:Integrable (fun x:Euclidean 2=>‖radialPower (Ioo 0 R) (-1) x‖^q):=by
    have hi:=(integrable_norm_rpow_iff (radialPower_measurable (n:=2) measurableSet_Ioo (-1)).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).2 H.1
    rwa [ENNReal.toReal_ofReal hq.le] at hi
  have E(x:Euclidean 2):(ENNReal.ofReal (radialPower (Ioo 0 R) (-1) x))^q=
    ENNReal.ofReal (‖radialPower (Ioo 0 R) (-1) x‖^q):=by
    rw [Real.norm_eq_abs,abs_of_nonneg (radialPower_nonneg _ _ _),
      ENNReal.ofReal_rpow_of_nonneg (radialPower_nonneg _ _ _) hq.le]
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>Real.rpow_nonneg (norm_nonneg _) _),H.2]

/-- The exact inverse-distance convolution estimate with no source
Jacobian in the flat Lebesgue measure. -/
theorem flatInverseKernel_young {p q r R:ℝ}
    (hp:1<p)(hq:1<q)(hq2:q<2)(hpr:p<r)(hqr:q<r)
    (hex:1/p+1/q=1+1/r)(hR:0<R){f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 R) (-1) y)) x ^ r)≤
     (∫⁻ y,f y^p)^(r/p) *
      (ENNReal.ofReal (euclideanSurfaceMass 2*(R^(2-q)/(2-q))))^(r/q):=by
  have H:=positiveEuclideanConvolution_young hp hq hpr hqr hex hf
      ((radialPower_measurable (n:=2) (s:=Ioo 0 R) measurableSet_Ioo (-1)).ennreal_ofReal)
  rwa [flatInverseKernel_lintegral_moment (by linarith : 0<q) hq2 hR] at H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
