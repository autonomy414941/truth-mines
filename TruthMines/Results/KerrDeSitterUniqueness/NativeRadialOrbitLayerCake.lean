/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitCap
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Radial orbit kernel bounds from cap growth

The layer-cake estimate applies to the true product angular measure
with its source Jacobians. All inverse powers are separated from the
coincident meridional orbit. The critical logarithm and higher inverse
powers are the actual radial integrals of the cap bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem layer_inverse_integral (p:ℕ){d s:ℝ}(hd:0<d)(hds:d≤s):
    (∫ t in d..s,(p:ℝ)/t^(p+1))=(d^p)⁻¹-(s^p)⁻¹:=by
  have hc:ContinuousOn (fun t:ℝ=>(p:ℝ)/t^(p+1)) (Icc d s):=
    continuous_const.continuousOn.div (continuous_id.pow _).continuousOn
      (fun t ht=>pow_ne_zero _ ((hd.trans_le ht.1).ne'))
  have hder(t:ℝ)(ht:t∈uIcc d s):
      HasDerivAt (fun x:ℝ=> -(x^p)⁻¹) ((p:ℝ)/t^(p+1)) t:=by
    rw [uIcc_of_le hds] at ht
    have ht':0<t:=hd.trans_le ht.1
    have H:=(((hasDerivAt_pow p t).inv (pow_ne_zero _ ht'.ne')).neg)
    convert H using 1
    by_cases hp:p=0
    · simp [hp]
    · have E:p=(p-1)+1:=by omega
      conv_lhs => rw [show p+1=(p-1)+2 by omega,pow_add]
      have hh:t^p=t^(p-1)*t:=by conv_lhs => rw [E,pow_succ]
      rw [hh]
      field_simp [ht'.ne']
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hc.intervalIntegrable_of_Icc hds)
  rw [H]
  ring

/-- The exact cap-growth layer-cake inequality. It is formulated for a
measured orbit to separate geometric bounds from the integration step. -/
theorem inverse_kernel_layer_bound {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[SFinite μ](D:Ω→ℝ)(hDm:Measurable D)
    {d s C:ℝ}(hd:0<d)(hds:d≤s)(_hC:0≤C)(m p:ℕ)
    (hD:∀x,d≤D x)(hcap:∀t>0,μ {x|D x<t}≤ENNReal.ofReal (C*t^m)):
    (∫⁻ x in {x|D x<s},ENNReal.ofReal ((D x^p)⁻¹) ∂μ)≤
      ENNReal.ofReal (C*s^m/(s^p))+
        ∫⁻ t in Ioc d s,ENNReal.ofReal ((C*(p:ℝ))*t^m/t^(p+1)):=by
  let A: Set Ω:={x|D x<s}
  have hAm:MeasurableSet A:=measurableSet_lt hDm measurable_const
  let ν:=μ.restrict A
  let τ:Measure ℝ:=volume.restrict (Ioc d s)
  let g:=fun t:ℝ=>(p:ℝ)/t^(p+1)
  let F:=fun z:Ω×ℝ=>if D z.1<z.2 then ENNReal.ofReal (g z.2) else 0
  have hFm:Measurable F:=by
    unfold F g
    exact Measurable.ite (measurableSet_lt (hDm.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const
  have hs:0<s:=hd.trans_le hds
  have hp(t:ℝ)(ht:0<t):0≤g t:=by unfold g;positivity
  have E:∀ᵐ x ∂ν,ENNReal.ofReal ((D x^p)⁻¹)=
      ENNReal.ofReal ((s^p)⁻¹)+∫⁻ t,F (x,t) ∂τ:=by
    filter_upwards [ae_restrict_mem hAm] with x hx
    have hxs:D x<s:=hx
    have hdx:0<D x:=hd.trans_le (hD x)
    have hf:(fun t=>F (x,t))=(Ioi (D x)).indicator (fun t=>ENNReal.ofReal (g t)):=by
      funext t
      simp [F,indicator,mem_Ioi]
    rw [hf,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
    rw [show Ioi (D x) ∩ Ioc d s=Ioc (D x) s by
      ext t; simp only [mem_inter_iff,mem_Ioi,mem_Ioc];exact
        ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,(hD x).trans_lt h.1,h.2⟩⟩]
    have hgc:ContinuousOn g (Icc (D x) s):=
      continuous_const.continuousOn.div (continuous_id.pow _).continuousOn
        (fun t ht=>pow_ne_zero _ ((hdx.trans_le ht.1).ne'))
    have hgi:IntegrableOn g (Ioc (D x) s):=
      (hgc.intervalIntegrable_of_Icc hxs.le).1
    rw [←ofReal_integral_eq_lintegral_ofReal hgi]
    · rw [←intervalIntegral.integral_of_le hxs.le]
      unfold g
      rw [layer_inverse_integral p hdx hxs.le]
      have hn:0≤(D x^p)⁻¹-(s^p)⁻¹:=sub_nonneg.mpr
        ((inv_le_inv₀ (by positivity) (by positivity)).2
          (pow_le_pow_left₀ hdx.le hxs.le _))
      rw [←ENNReal.ofReal_add (by positivity) hn]
      congr 1
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hp t (hdx.trans ht.1)
  have hbound:∀ᵐ t ∂τ,(∫⁻ x,F (x,t) ∂ν)≤ENNReal.ofReal ((C*(p:ℝ))*t^m/t^(p+1)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0:0<t:=hd.trans ht.1
    have E2:(fun x=>F (x,t))={x|D x<t}.indicator (fun _=>ENNReal.ofReal (g t)):=by
      funext x;simp [F,indicator]
    rw [E2,lintegral_indicator_const (measurableSet_lt hDm measurable_const)]
    have H:ν {x|D x<t}≤ENNReal.ofReal (C*t^m):=
      (Measure.restrict_le_self _).trans (hcap t ht0)
    calc
      _≤ENNReal.ofReal (g t)*ENNReal.ofReal (C*t^m):=by gcongr
      _=_:=by
        rw [←ENNReal.ofReal_mul (hp t ht0)]
        congr 1
        unfold g
        ring
  change (∫⁻ x,ENNReal.ofReal ((D x^p)⁻¹) ∂ν)≤_
  rw [lintegral_congr_ae E,lintegral_add_left measurable_const,lintegral_const]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  apply add_le_add ?_ (lintegral_mono_ae hbound)
  have hν:ν univ≤ENNReal.ofReal (C*s^m):=by
    change (μ.restrict A) univ≤_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hcap s hs
  calc
    _≤ENNReal.ofReal ((s^p)⁻¹)*ENNReal.ofReal (C*s^m):=by gcongr
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring

/-- The critical, logarithmic case of the radial-orbit potential. -/
theorem inverse_kernel_critical_bound {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[SFinite μ](D:Ω→ℝ)(hDm:Measurable D)
    {d s C:ℝ}(hd:0<d)(hds:d≤s)(hC:0≤C)(m:ℕ)
    (hD:∀x,d≤D x)(hcap:∀t>0,μ {x|D x<t}≤ENNReal.ofReal (C*t^m)):
    (∫⁻ x in {x|D x<s},ENNReal.ofReal ((D x^m)⁻¹) ∂μ)≤
      ENNReal.ofReal (C*(1+(m:ℝ)*Real.log (s/d))):=by
  have hs:0<s:=hd.trans_le hds
  have H:=inverse_kernel_layer_bound μ D hDm hd hds hC m m hD hcap
  apply H.trans
  have hE:(∫⁻ t in Ioc d s,ENNReal.ofReal ((C*(m:ℝ))*t^m/t^(m+1)))=
      ENNReal.ofReal ((C*(m:ℝ))*Real.log (s/d)):=by
    have hc:ContinuousOn (fun t:ℝ=>(C*(m:ℝ))*t⁻¹) (Icc d s):=
      continuous_const.continuousOn.mul (continuous_id.continuousOn.inv₀
        (fun t ht=>(hd.trans_le ht.1).ne'))
    have hI:IntegrableOn (fun t:ℝ=>(C*(m:ℝ))*t⁻¹) (Ioc d s):=
      (hc.intervalIntegrable_of_Icc hds).1
    calc
      _=∫⁻ t in Ioc d s,ENNReal.ofReal ((C*(m:ℝ))*t⁻¹):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        congr 1
        rw [pow_succ]
        field_simp [(hd.trans ht.1).ne']
      _=_:=by
        rw [←ofReal_integral_eq_lintegral_ofReal hI]
        · rw [←intervalIntegral.integral_of_le hds,intervalIntegral.integral_const_mul,
            integral_inv_of_pos hd hs]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (by positivity) (inv_nonneg.mpr (hd.trans ht.1).le)
  rw [hE,show C*s^m/s^m=C by field_simp]
  rw [←ENNReal.ofReal_add hC (mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hds))))]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

/-- A positive excess power gives the far-field inverse power bound,
independent of the outer cutoff radius. -/
theorem inverse_kernel_positive_power_bound {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[SFinite μ](D:Ω→ℝ)(hDm:Measurable D)
    {d s C:ℝ}(hd:0<d)(hds:d≤s)(hC:0≤C)(m k:ℕ)(hk:0<k)
    (hD:∀x,d≤D x)(hcap:∀t>0,μ {x|D x<t}≤ENNReal.ofReal (C*t^m)):
    (∫⁻ x in {x|D x<s},ENNReal.ofReal ((D x^(m+k))⁻¹) ∂μ)≤
      ENNReal.ofReal (C*(1+((m+k:ℕ):ℝ)/k)*(d^k)⁻¹):=by
  have hs:0<s:=hd.trans_le hds
  have H:=inverse_kernel_layer_bound μ D hDm hd hds hC m (m+k) hD hcap
  apply H.trans
  let p:ℝ:=(m+k:ℕ)
  have hpk:0≤C*p:=by dsimp[p];positivity
  have hIeq:(∫⁻ t in Ioc d s,ENNReal.ofReal ((C*p)*t^m/t^(m+k+1)))=
      ENNReal.ofReal ((C*p)*(((d^k)⁻¹-(s^k)⁻¹)/(k:ℝ))):=by
    have hc:ContinuousOn (fun t:ℝ=>(C*p)*(k:ℝ)/t^(k+1)/(k:ℝ)) (Icc d s):=
      (continuous_const.continuousOn.div (continuous_id.pow _).continuousOn
        (fun t ht=>pow_ne_zero _ ((hd.trans_le ht.1).ne'))).div_const _
    have hk':(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    have hI:IntegrableOn (fun t:ℝ=>(C*p)*(k:ℝ)/t^(k+1)/(k:ℝ)) (Ioc d s):=
      (hc.intervalIntegrable_of_Icc hds).1
    calc
      _=∫⁻ t in Ioc d s,ENNReal.ofReal ((C*p)*(k:ℝ)/t^(k+1)/(k:ℝ)):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        congr 1
        rw [show m+k+1=m+(k+1) by omega,pow_add]
        field_simp [(hd.trans ht.1).ne',hk']
      _=_:=by
        rw [←ofReal_integral_eq_lintegral_ofReal hI]
        · rw [←intervalIntegral.integral_of_le hds,intervalIntegral.integral_div]
          have E:(∫ t in d..s,(C*p)*(k:ℝ)/t^(k+1))=
              (C*p)*(∫ t in d..s,(k:ℝ)/t^(k+1)):=by
            rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
            intro t ht;ring
          rw [E,layer_inverse_integral k hd hds]
          congr 1
          ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0:0<t:=hd.trans ht.1
          positivity
  change ENNReal.ofReal (C*s^m/s^(m+k))+
    (∫⁻ t in Ioc d s,ENNReal.ofReal ((C*p)*t^m/t^(m+k+1)))≤_
  rw [hIeq,show C*s^m/s^(m+k)=C*(s^k)⁻¹ by rw [pow_add];field_simp [hs.ne']]
  have hk0:0<(k:ℝ):=by exact_mod_cast hk
  have hdif:0≤(d^k)⁻¹-(s^k)⁻¹:=sub_nonneg.mpr
    ((inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ hd.le hds _))
  rw [←ENNReal.ofReal_add (by positivity) (mul_nonneg hpk (div_nonneg hdif hk0.le))]
  apply ENNReal.ofReal_le_ofReal
  have A:(s^k)⁻¹≤(d^k)⁻¹:=by linarith only [hdif]
  have B:(C*p)*(((d^k)⁻¹-(s^k)⁻¹)/(k:ℝ))≤(C*p)*((d^k)⁻¹/(k:ℝ)):=by
    gcongr
    exact sub_le_self _ (by positivity)
  have A':C*(s^k)⁻¹≤C*(d^k)⁻¹:=mul_le_mul_of_nonneg_left A hC
  dsimp[p] at B
  calc
    _≤C*(d^k)⁻¹+(C*(m+k:ℕ))*((d^k)⁻¹/(k:ℝ)):=add_le_add A' B
    _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
