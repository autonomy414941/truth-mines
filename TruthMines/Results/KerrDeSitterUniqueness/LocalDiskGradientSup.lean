/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! The native planar segment estimate gives the local sup bound for
a gradient moment of order t>2. Its actual inverse-distance kernel
has the required conjugate integrability q<2; Hölder's inequality
and the ordinary L1 mean bound close the estimate. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem inverseDiskKernel_real_moment {D q:ℝ}(hD:0<D)(hq:0<q)(hq':q<2):
    Integrable (fun y=>inverseDiskKernel D y^q) (volume:Measure Plane) ∧
      (∫ y,inverseDiskKernel D y^q)=surfaceMass*(D^(2-q)/(2-q)):=by
  let K:=fun y:Plane=>inverseDiskKernel D y^q
  have hK:Measurable K:=(inverseDiskKernel_measurable D).pow_const q
  have hK0(y:Plane):0≤K y:=Real.rpow_nonneg (inverseDiskKernel_nonneg D y) _
  have H:=inverseDiskKernel_power_integral hD hq hq'
  have E:(fun y=>ENNReal.ofReal (K y))=
      fun y=>(ENNReal.ofReal (inverseDiskKernel D y))^q:=by
    funext y
    exact (ENNReal.ofReal_rpow_of_nonneg (inverseDiskKernel_nonneg D y) hq.le).symm
  have hI:Integrable K (volume:Measure Plane):=
    ⟨hK.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hK0)).2
      (by rw [E,H];exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  have h:=ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hK0)
  rw [E,H] at h
  have hC:0≤surfaceMass*(D^(2-q)/(2-q)):=
    mul_nonneg surfaceMass_pos.le (div_nonneg (Real.rpow_nonneg hD.le _) (by linarith))
  have hI0:0≤∫ y,K y:=integral_nonneg hK0
  have eq:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hI0,ENNReal.toReal_ofReal hC] at eq
  exact eq

private theorem inverseDiskKernel_shifted_Lp {D q:ℝ}(hD:0<D)(hq:0<q)(hq':q<2)(x:Plane):
    MemLp (fun y=>inverseDiskKernel D (x-y)) (ENNReal.ofReal q) volume ∧
      (∫ y,inverseDiskKernel D (x-y)^q)=surfaceMass*(D^(2-q)/(2-q)):=by
  obtain ⟨hi,H⟩:=inverseDiskKernel_real_moment hD hq hq'
  have hmp:MeasurePreserving (fun y:Plane=>x-y) volume volume:=by
    have h:=(measurePreserving_add_left (volume:Measure Plane) x).comp
      (Measure.measurePreserving_neg (volume:Measure Plane))
    simpa [sub_eq_add_neg,Function.comp_def] using h
  have hem:MeasurableEmbedding (fun y:Plane=>x-y):=by
    have h:=((Homeomorph.neg Plane).trans (Homeomorph.addLeft x)).measurableEmbedding
    have E:(fun y:Plane=>x-y)=⇑((Homeomorph.neg Plane).trans (Homeomorph.addLeft x)):=by
      funext y
      change x-y=x+(-y)
      abel
    rw [E]
    exact h
  have hm:Measurable (fun y=>inverseDiskKernel D (x-y)):=
    (inverseDiskKernel_measurable D).comp (measurable_const.sub measurable_id)
  refine ⟨?_,(hmp.integral_comp hem (fun y=>inverseDiskKernel D y^q)).trans H⟩
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp [hq]) ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs,abs_of_nonneg (inverseDiskKernel_nonneg D _)]
  exact hmp.integrable_comp_of_integrable hi

private theorem diskGradient_power_Lp {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)
    (c:Plane)(D:ℝ){t:ℝ}(ht:0<t):
    MemLp (diskGradient u c D) (ENNReal.ofReal t) volume ∧
      (∫ y,diskGradient u c D y^t)=∫ y in ball c D,gradientMagnitude u y^t:=by
  have E:(fun y=>diskGradient u c D y^t)=(ball c D).indicator (fun y=>gradientMagnitude u y^t):=by
    funext y
    by_cases hy:y∈ball c D
    · rw [diskGradient,indicator_of_mem hy,indicator_of_mem hy]
    · rw [diskGradient,indicator_of_notMem hy,indicator_of_notMem hy,Real.zero_rpow ht.ne']
  have hi:IntegrableOn (fun y=>gradientMagnitude u y^t) (ball c D):=
    continuous_integrableOn_ball ((gradientMagnitude_continuous hu).rpow_const (fun _=>Or.inr ht.le)) c D
  refine ⟨?_,by rw [E,integral_indicator measurableSet_ball]⟩
  apply (integrable_norm_rpow_iff (diskGradient_measurable hu c D).aestronglyMeasurable
    (by simp [ht]) ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal ht.le,Real.norm_eq_abs,abs_of_nonneg (diskGradient_nonneg u c D _)]
  rw [E,integrable_indicator_iff measurableSet_ball]
  exact hi

theorem disk_gradient_mass_sup_bound {R t M N:ℝ}(hR:0<R)(ht:2<t)(_hM:0≤M)(_hN:0≤N)
    (c:Plane)(u:Plane→ℝ)(hu:ContDiff ℝ ∞ u)
    (hMass:(∫ y in ball c R,|u y|)≤M)
    (hGrad:(∫ y in ball c (3*R),‖fderiv ℝ u y‖^t)≤N)
    {x:Plane}(hx:x∈ball c R):
    |u x|≤M/(surfaceMass*R^2/2)+4/surfaceMass*
      N^(1/t:ℝ)*(surfaceMass*((2*R)^(2-t/(t-1))/(2-t/(t-1))))^(1/(t/(t-1)):ℝ):=by
  let q:=t/(t-1)
  have ht0:0<t:=by linarith
  have ht1:1<t:=by linarith
  have ht':0<t-1:=by linarith
  have hq:0<q:=div_pos ht0 ht'
  have hq':q<2:=(div_lt_iff₀ ht').mpr (by linarith)
  have htq:t.HolderConjugate q:=by
    apply Real.holderConjugate_iff.mpr
    refine ⟨ht1,?_⟩
    unfold q
    field_simp [ht0.ne',ht'.ne']
    ring
  let A:=surfaceMass*((2*R)^(2-q)/(2-q))
  have hA:0≤A:=mul_nonneg surfaceMass_pos.le (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
  obtain ⟨hK,HK⟩:=inverseDiskKernel_shifted_Lp (D:=2*R) (by positivity) hq hq' x
  obtain ⟨hF,HF⟩:=diskGradient_power_Lp hu c (3*R) ht0
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=(volume:Measure Plane)) htq
    (Eventually.of_forall (diskGradient_nonneg u c (3*R)))
    (Eventually.of_forall fun y=>inverseDiskKernel_nonneg (2*R) (x-y)) hF hK
  rw [HF,HK] at H
  have hH:(∫ y,inverseDiskKernel (2*R) (x-y)*diskGradient u c (3*R) y)≤
      N^(1/t:ℝ)*A^(1/q:ℝ):=by
    simp_rw [mul_comm (inverseDiskKernel (2*R) _)]
    exact H.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball (fun y _=>Real.rpow_nonneg (norm_nonneg _) _))
        hGrad (by positivity)) (Real.rpow_nonneg hA _))
  have hm:volume.real (ball c R)=surfaceMass*R^2/2:=by
    rw [surfaceMass_eq_two_pi,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=1)
      (show Module.finrank ℝ Plane=2*1 by simp)]
    simp [ENNReal.toReal_ofReal,hR.le,Real.pi_nonneg]
    ring
  have hm0:0<surfaceMass*R^2/2:=div_pos (mul_pos surfaceMass_pos (sq_pos_of_pos hR)) (by norm_num)
  have hmean:|diskMean u c R|≤M/(surfaceMass*R^2/2):=by
    unfold diskMean
    rw [hm,abs_div,abs_of_pos hm0]
    apply div_le_div_of_nonneg_right _ hm0.le
    exact (show |∫ y in ball c R,u y|≤∫ y in ball c R,|u y| by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict (ball c R)) u).trans hMass
  have hdev:|u x-diskMean u c R|≤4/surfaceMass*(N^(1/t:ℝ)*A^(1/q:ℝ)):=
    (diskMean_deviation_le_kernel hu hR hx).trans
      (mul_le_mul_of_nonneg_left hH (div_nonneg (by norm_num) surfaceMass_pos.le))
  calc |u x|=|(u x-diskMean u c R)+diskMean u c R|:=by rw [sub_add_cancel]
    _≤|u x-diskMean u c R|+|diskMean u c R|:=abs_add_le _ _
    _≤_:=by
      change _≤M/(surfaceMass*R^2/2)+4/surfaceMass*N^(1/t:ℝ)*A^(1/q:ℝ)
      linarith only [hdev,hmean,show 4/surfaceMass*(N^(1/t:ℝ)*A^(1/q:ℝ))=
        4/surfaceMass*N^(1/t:ℝ)*A^(1/q:ℝ) by ring]

/-- Uniform sup bound for actual smooth functions on a disk with an
absolute mass bound and a gradient power moment above dimension two. -/
theorem disk_gradient_mass_local_sup {R t M N:ℝ}(hR:0<R)(ht:2<t)(hM:0≤M)(hN:0≤N):
    ∃C≥0,∀(c:Plane)(u:Plane→ℝ),ContDiff ℝ ∞ u→
      (∫ y in ball c R,|u y|)≤M→
      (∫ y in ball c (3*R),‖fderiv ℝ u y‖^t)≤N→
      ∀x∈ball c R,|u x|≤C:=by
  let q:=t/(t-1)
  let C:=M/(surfaceMass*R^2/2)+4/surfaceMass*N^(1/t:ℝ)*
    (surfaceMass*((2*R)^(2-q)/(2-q)))^(1/q:ℝ)
  have hq':q<2:=(div_lt_iff₀ (by linarith : 0<t-1)).mpr (by linarith)
  have hsm:=surfaceMass_pos
  have hC:0≤C:=by
    unfold C
    exact add_nonneg (div_nonneg hM (by positivity)) (mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) hsm.le) (Real.rpow_nonneg hN _))
      (Real.rpow_nonneg (mul_nonneg hsm.le (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))) _))
  exact ⟨C,hC,fun c u hu hMass hGrad x hx=>disk_gradient_mass_sup_bound hR ht hM hN c u hu hMass hGrad hx⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
