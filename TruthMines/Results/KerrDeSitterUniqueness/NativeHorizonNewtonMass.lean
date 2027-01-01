/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMeasure
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogKernel
import Mathlib.Tactic

/-! The genuine local Newton mass becomes uniformly small with the
radius under a fixed flat Lᵖ bound, for every p>1. A logarithmic
majorant is bounded by a sufficiently small inverse power, whose
exact two-dimensional Lᑫ mass is evaluated using polar integration. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem newtonLogSq_le_power {q d:ℝ}(hq:0<q)(hd:0<d)(hd1:d≤1):
    newtonLogSq (d^2)≤(1+2*q)*d^(-(1/q)):=by
  let v:=d^(-(1/q:ℝ))
  have hl:Real.log d≤0:=Real.log_nonpos hd.le hd1
  have hv:0<v:=Real.rpow_pos_of_pos hd _
  have hv1:1≤v:=by
    unfold v
    rw [Real.rpow_def_of_pos hd]
    exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hl (neg_nonpos.mpr (by positivity)))
  have H:=Real.log_le_sub_one_of_pos hv
  have E:Real.log v= -(1/q)*Real.log d:=Real.log_rpow hd _
  rw [E] at H
  have J:-(2*Real.log d)≤2*q*(v-1):=by
    have J':2*q*(-(1/q)*Real.log d)≤2*q*(v-1):=mul_le_mul_of_nonneg_left H (by positivity)
    have E':2*q*(-(1/q)*Real.log d)=-(2*Real.log d):=by field_simp [hq.ne']
    rwa [E'] at J'
  unfold newtonLogSq
  rw [Real.log_pow]
  norm_num
  rw [max_eq_right (by linarith : 0≤ -(2*Real.log d))]
  have vE:v=d^(-q⁻¹):=by simp [v,one_div]
  rw [←vE]
  nlinarith only [J,hv1,hq]

private theorem newtonPower_rpow {q:ℝ}(hq:0<q)(c x:E₂):
    (‖c-x‖^(-(1/q:ℝ)))^q=‖c-x‖^(-1:ℝ):=by
  rw [←Real.rpow_mul (norm_nonneg _)]
  congr 1
  field_simp [hq.ne']

private theorem newtonPower_integrable {c:E₂}{ε q:ℝ}(hε:0<ε)(hq:0<q):
    MemLp (fun x:E₂=>‖c-x‖^(-(1/q:ℝ))) (ENNReal.ofReal q) (volume.restrict (ball c ε)):=by
  have hf:Measurable (fun x:E₂=>‖c-x‖^(-(1/q:ℝ))):=by fun_prop
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [hq]) ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [newtonPower_rpow hq]
  simp_rw [norm_sub_rev c]
  exact integrableOn_ball_translate (integrableOn_norm_rpow (p:=1) hε (by norm_num))

private theorem newtonPower_moment {c:E₂}{ε q:ℝ}(hε:0<ε)(hq:0<q):
    (∫ x in ball c ε,(‖c-x‖^(-(1/q:ℝ)))^q)=surfaceMass*ε:=by
  simp_rw [newtonPower_rpow hq,norm_sub_rev c]
  rw [integral_ball_sub_translate (fun x:E₂=>‖x‖^(-1:ℝ)) c ε,
    integral_norm_rpow hε (by norm_num : (1:ℝ)<2)]
  norm_num

/-- Actual local Newton mass, bounded by the ordinary flat Lᵖ
moment times an explicit vanishing radius factor. All exponents
p,q>1 with conjugate reciprocals are admitted. -/
theorem horizonNewton_lintegral_le_holder (z:E₄)(f:E₂→ℝ)
    (hf:Measurable f)(hn:∀x,0≤f x){ε R p q:ℝ}
    (hε:0<ε)(hε1:ε≤1)(hR:‖radialProj4 z‖+ε≤R)
    (hpq:p.HolderConjugate q)
    (hLp:MemLp f (ENNReal.ofReal p) (volume.restrict (ball (newtonFlatPoint z) ε))):
    (∫⁻ w in ball z ε, ENNReal.ofReal ((‖z-w‖^2)⁻¹*f (newtonFlatPoint w)))≤
      ENNReal.ofReal (newtonLogConstant R*(1+2*q)*
        (∫ x in ball (newtonFlatPoint z) ε,f x^p)^(1/p:ℝ)*(surfaceMass*ε)^(1/q:ℝ)):=by
  let c:=newtonFlatPoint z
  let μ:Measure E₂:=volume.restrict (ball c ε)
  let K:=fun x:E₂=>‖c-x‖^(-(1/q:ℝ))
  let C:=newtonLogConstant R*(1+2*q)
  have hq:0<q:=hpq.symm.pos
  have hC:0≤C:=mul_nonneg (newtonLogConstant_pos R).le (by positivity)
  have hK:∀x,0≤K x:=fun x=>Real.rpow_nonneg (norm_nonneg _) _
  have hKlp:MemLp K (ENNReal.ofReal q) μ:=newtonPower_integrable hε hq
  have hconj:=hpq.ennrealOfReal
  have hMul:Integrable (fun x=>C*(f x*K x)) μ:=(hLp.integrable_mul hKlp).const_mul C
  have hb:=horizonNewton_lintegral_le_log z f hf hn hε hR
  apply hb.trans
  calc
    _≤∫⁻ x in ball c ε,ENNReal.ofReal (C*(f x*K x)):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae ((volume:Measure E₂).ae_ne c)] with x hx hxc
      have hd:0<‖c-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxc.symm)
      have hd1:‖c-x‖≤1:=by
        rw [norm_sub_rev]
        exact (show ‖x-c‖<ε by simpa [mem_ball,dist_eq_norm] using hx).le.trans hε1
      apply ENNReal.ofReal_le_ofReal
      have J:=newtonLogSq_le_power hq hd hd1
      calc _≤newtonLogConstant R*((1+2*q)*‖c-x‖^(-(1/q:ℝ)))*f x:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left J (newtonLogConstant_pos R).le) (hn x)
        _=C*(f x*K x):=by unfold C K;ring
    _=ENNReal.ofReal (∫ x,C*(f x*K x) ∂μ):=
      (ofReal_integral_eq_lintegral_ofReal hMul (Eventually.of_forall fun x=>
        mul_nonneg hC (mul_nonneg (hn x) (hK x)))).symm
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq
        (Eventually.of_forall hn) (Eventually.of_forall hK) hLp hKlp
      rw [show (∫ x,K x^q ∂μ)=surfaceMass*ε from newtonPower_moment hε hq] at H
      change C*(∫ x,f x*K x ∂μ)≤_
      exact (mul_le_mul_of_nonneg_left H hC).trans_eq (by unfold μ C c;ring)

/-- In particular the actual real Newton integrand is integrable on the
lifted ball. Its ordinary integral obeys the same quantitative bound. -/
theorem horizonNewton_integral_le_holder (z:E₄)(f:E₂→ℝ)
    (hf:Measurable f)(hn:∀x,0≤f x){ε R p q:ℝ}
    (hε:0<ε)(hε1:ε≤1)(hR:‖radialProj4 z‖+ε≤R)
    (hpq:p.HolderConjugate q)
    (hLp:MemLp f (ENNReal.ofReal p) (volume.restrict (ball (newtonFlatPoint z) ε))):
    IntegrableOn (fun w=> (‖z-w‖^2)⁻¹*f (newtonFlatPoint w)) (ball z ε) ∧
    (∫ w in ball z ε,(‖z-w‖^2)⁻¹*f (newtonFlatPoint w))≤
      newtonLogConstant R*(1+2*q)*
        (∫ x in ball (newtonFlatPoint z) ε,f x^p)^(1/p:ℝ)*(surfaceMass*ε)^(1/q:ℝ):=by
  let g:=fun w:E₄=>(‖z-w‖^2)⁻¹*f (newtonFlatPoint w)
  have gm:Measurable g:=(show Measurable (fun w:E₄=>(‖z-w‖^2)⁻¹) by fun_prop).mul
    (hf.comp newtonFlatPoint_measurable)
  have gn:∀ᵐ w ∂volume.restrict (ball z ε),0≤g w:=
    Eventually.of_forall fun w=>mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hn _)
  have B:=horizonNewton_lintegral_le_holder z f hf hn hε hε1 hR hpq hLp
  have gi:Integrable g (volume.restrict (ball z ε)):=
    ⟨gm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal gn).2 (lt_of_le_of_lt B ENNReal.ofReal_lt_top)⟩
  refine ⟨gi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal gi gn] at B
  have hq:0<q:=hpq.symm.pos
  have hp:0<p:=hpq.pos
  have hI:0≤∫ x in ball (newtonFlatPoint z) ε,f x^p:=
    integral_nonneg (fun x=>Real.rpow_nonneg (hn x) _)
  have hC:=newtonLogConstant_pos R
  have hS:=surfaceMass_pos
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 B

theorem horizonNewton_holder_rate_zero {q:ℝ}(hq:0<q)(R M:ℝ):
    Tendsto (fun ε:ℝ=>newtonLogConstant R*(1+2*q)*M*(surfaceMass*ε)^(1/q:ℝ))
      (𝓝[>] 0) (𝓝 0):=by
  have he:ContinuousAt (fun ε:ℝ=>surfaceMass*ε) 0:=(continuous_const.mul continuous_id).continuousAt
  have hc:ContinuousAt (fun x:ℝ=>x^(1/q:ℝ)) 0:=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have he':Tendsto (fun ε:ℝ=>surfaceMass*ε) (𝓝 0) (𝓝 0):=by simpa using he.tendsto
  have H:=hc.tendsto.comp he'
  have H':Tendsto (fun ε:ℝ=>(surfaceMass*ε)^(1/q:ℝ)) (𝓝 0) (𝓝 0):=by
    rw [Real.zero_rpow (div_ne_zero one_ne_zero hq.ne')] at H
    exact H
  have J:Tendsto (fun ε:ℝ=>newtonLogConstant R*(1+2*q)*M*(surfaceMass*ε)^(1/q:ℝ))
    (𝓝 0) (𝓝 ((newtonLogConstant R*(1+2*q)*M)*0)):=tendsto_const_nhds.mul H'
  simpa only [mul_zero] using J.mono_left nhdsWithin_le_nhds

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
