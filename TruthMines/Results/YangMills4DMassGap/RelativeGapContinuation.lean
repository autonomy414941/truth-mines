/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Relative spectral continuation with a shorter-time trace margin

A positive absolutely continuous gap with the explicit relative
variation bound stays within a fixed factor of its initial value.
The scalar Boltzmann weights then have summably dominated
first-variation bounds, including the sharper irrelevant scale
factor. Absolute continuity, rather than differentiability at
every parameter, is retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

private theorem ac_abs_sub_le {g:ℝ→ℝ}(hg:AbsolutelyContinuousOnInterval g 0 1)
    {C x y:ℝ}(hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1)
    (hd:∀ᵐ t:ℝ,t∈Icc (0:ℝ) 1→|deriv g t|≤C):
    |g y-g x|≤C*|y-x|:=by
  have hsub:uIcc x y⊆uIcc (0:ℝ) 1:=by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hx hy
  have h:=hg.mono hsub
  rw [←h.integral_deriv_eq_sub,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hd] with t ht hT
  rw [Real.norm_eq_abs]
  exact ht (by simpa only [uIcc_of_le zero_le_one] using hsub (uIoc_subset_uIcc hT))

private theorem ac_comp_log {g:ℝ→ℝ}(hg:AbsolutelyContinuousOnInterval g 0 1)
    (hp:∀t∈Icc (0:ℝ) 1,0<g t):
    AbsolutelyContinuousOnInterval (Real.log∘g) 0 1:=by
  have hc:ContinuousOn g (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using hg.continuousOn
  obtain ⟨x,hx,hxmin⟩:=isCompact_Icc.exists_isMinOn ⟨0,by simp⟩ hc
  obtain ⟨M,hM⟩:=hg.exists_bound
  have hx0:=hp x hx
  have hmap:MapsTo g (uIcc (0:ℝ) 1) (Icc (g x) M):=by
    intro t ht
    have ht':t∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using ht
    exact ⟨hxmin ht',(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM t ht)⟩
  have hs:ContDiffOn ℝ 1 Real.log (Icc (g x) M):=
    Real.contDiffOn_log.mono (fun t ht=>by
      exact mem_compl_singleton_iff.mpr (hx0.trans_le ht.1).ne')
  obtain ⟨K,hK⟩:=hs.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap hg

private theorem ac_comp_exp {g:ℝ→ℝ}(hg:AbsolutelyContinuousOnInterval g 0 1):
    AbsolutelyContinuousOnInterval (Real.exp∘g) 0 1:=by
  obtain ⟨M,hM⟩:=hg.exists_bound
  have hmap:MapsTo g (uIcc (0:ℝ) 1) (Icc (-M) M):=by
    intro t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ht)
  have hs:ContDiffOn ℝ 1 Real.exp (Icc (-M) M):=Real.contDiff_exp.contDiffOn
  obtain ⟨K,hK⟩:=hs.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap hg

/-- Relative continuation of one genuine gap from the a.e. variation
inequality, with the exact factors 3/4 and 4/3. -/
theorem relativeGap_continuation {E:ℝ→ℝ}{K a b:ℝ}
    (hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hAC:AbsolutelyContinuousOnInterval E 0 1)
    (hpos:∀t∈Icc (0:ℝ) 1,0<E t)
    (hvar:∀ᵐ t:ℝ,t∈Icc (0:ℝ) 1→
      |deriv E t|≤K*E t*(a+b*min ((E t)^2) 1))
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ))
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    (3/4:ℝ)*E 0≤E t ∧ E t≤(4/3:ℝ)*E 0:=by
  let g:=Real.log∘E
  have hg:AbsolutelyContinuousOnInterval g 0 1:=ac_comp_log hAC hpos
  have hd:∀ᵐ t:ℝ,t∈Icc (0:ℝ) 1→|deriv g t|≤K*(a+b):=by
    filter_upwards [hAC.ae_differentiableAt,hvar] with x hx hv hxt
    have hp:=hpos x hxt
    have hDE:=hx (by simpa only [uIcc_of_le zero_le_one] using hxt)
    have H:HasDerivAt g (deriv E x/E x) x:=by
      simpa only [div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_log hp.ne').comp x hDE.hasDerivAt
    rw [H.deriv,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      _≤K*E x*(a+b*min ((E x)^2) 1):=hv hxt
      _≤K*E x*(a+b*1):=mul_le_mul_of_nonneg_left
        (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)) (mul_nonneg hK hp.le)
      _=_:=by ring
  have h0:0∈Icc (0:ℝ) 1:=by simp
  have H:=ac_abs_sub_le hg h0 ht hd
  have HK:0≤K*(a+b):=mul_nonneg hK (add_nonneg ha hb)
  rw [sub_zero,abs_of_nonneg ht.1] at H
  have HH:|g t-g 0|≤Real.log (4/3:ℝ):=
    H.trans ((mul_le_of_le_one_right HK ht.2).trans hsmall)
  have hp:=hpos t ht
  have hp0:=hpos 0 h0
  have Hlo:= (abs_le.mp HH).1
  have Hhi:= (abs_le.mp HH).2
  have hlog:0<Real.log (4/3:ℝ):=Real.log_pos (by norm_num)
  have hlogLo:Real.log ((3/4:ℝ)*E 0)≤Real.log (E t):=by
    rw [Real.log_mul (by norm_num : (3/4:ℝ)≠0) hp0.ne',
      show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,Real.log_inv]
    change -(Real.log (4/3:ℝ))≤Real.log (E t)-Real.log (E 0) at Hlo
    linarith only [Hlo]
  have hlogHi:Real.log (E t)≤Real.log ((4/3:ℝ)*E 0):=by
    rw [Real.log_mul (by norm_num : (4/3:ℝ)≠0) hp0.ne']
    change Real.log (E t)-Real.log (E 0)≤Real.log (4/3:ℝ) at Hhi
    linarith only [Hhi]
  exact ⟨(Real.log_le_log_iff (by positivity) hp).mp hlogLo,
    (Real.log_le_log_iff hp (by positivity)).mp hlogHi⟩

/-- Shorter-time majorants retain the two exact elementary constants
from (6.8). -/
theorem first_gap_moment_le (y:ℝ):
    y*Real.exp (-y)≤(3*Real.exp (-1))*Real.exp (-(2/3)*y):=by
  have h:=Real.mul_exp_neg_le_exp_neg_one (y/3)
  calc
    _=3*((y/3)*Real.exp (-(y/3)))*Real.exp (-(2/3)*y):=by
      rw [mul_assoc 3 ((y/3)*Real.exp (-(y/3))) _,mul_assoc (y/3) _ _,←Real.exp_add]
      ring_nf
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (Real.exp_pos _).le

theorem third_gap_moment_le {y:ℝ}(hy:0≤y):
    y^3*Real.exp (-y)≤(9*Real.exp (-1))^3*Real.exp (-(2/3)*y):=by
  have h:=Real.mul_exp_neg_le_exp_neg_one (y/9)
  have H:0≤(y/9)*Real.exp (-(y/9)):=by positivity
  have hb:=pow_le_pow_left₀ H h 3
  calc
    _=9^3*((y/9)*Real.exp (-(y/9)))^3*Real.exp (-(2/3)*y):=by
      rw [mul_pow,←Real.exp_nat_mul, mul_assoc (9^3) _ _,mul_assoc ((y/9)^3) _ _,←Real.exp_add]
      norm_num
      ring_nf
    _≤9^3*(Real.exp (-1))^3*Real.exp (-(2/3)*y):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (Real.exp_pos _).le
    _=_:=by rw [mul_pow]

/-- Exact positive coefficient in the spectral derivative estimate
at physical side L. -/
def spectralVariationCoefficient (L K a b:ℝ):ℝ:=
  K*((3*Real.exp (-1))*a+(9*Real.exp (-1))^3*b/L^2)

theorem spectralVariationCoefficient_nonneg {L K a b:ℝ}
    (hK:0≤K)(ha:0≤a)(hb:0≤b):
    0≤spectralVariationCoefficient L K a b:=by
  unfold spectralVariationCoefficient
  positivity

/-- Each individual first- or second-time Boltzmann weight satisfies
the dominated Lipschitz estimate. This follows by FTC for the true
absolutely continuous weight, not a pointwise derivative assumption. -/
theorem relativeGap_weight_difference {E:ℝ→ℝ}{L K a b r:ℝ}
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)(hr:1≤r)
    (hAC:AbsolutelyContinuousOnInterval E 0 1)
    (hpos:∀t∈Icc (0:ℝ) 1,0<E t)
    (hvar:∀ᵐ t:ℝ,t∈Icc (0:ℝ) 1→
      |deriv E t|≤K*E t*(a+b*min ((E t)^2) 1))
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ))
    {x y:ℝ}(hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1):
    |Real.exp (-(r*L)*E y)-Real.exp (-(r*L)*E x)|≤
      (r*spectralVariationCoefficient L K a b*Real.exp (-(L/2)*E 0))*|y-x|:=by
  let g:=fun t=>Real.exp (-(r*L)*E t)
  have hg:AbsolutelyContinuousOnInterval g 0 1:=ac_comp_exp (hAC.const_mul (-(r*L)))
  apply ac_abs_sub_le hg hx hy
  filter_upwards [hAC.ae_differentiableAt,hvar] with t hdt htvar ht
  have hp:=hpos t ht
  have hEt:=relativeGap_continuation hK ha hb hAC hpos hvar hsmall ht
  have hDE:=hdt (by simpa only [uIcc_of_le zero_le_one] using ht)
  have hD:HasDerivAt g (Real.exp (-(r*L)*E t)*(-(r*L)*deriv E t)) t:=
    (hDE.hasDerivAt.const_mul (-(r*L))).exp
  let Y:=L*E t
  have hY:0≤Y:=mul_nonneg hL.le hp.le
  have hr0:0≤r:=zero_le_one.trans hr
  have hpow:K*E t*(a+b*min ((E t)^2) 1)≤K*E t*(a+b*(E t)^2):=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) (mul_nonneg hK hp.le)
  have hpre:Real.exp (-(r*L)*E t)≤Real.exp (-Y):=
    Real.exp_le_exp.mpr (by dsimp [Y];nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hY])
  have hshort:Real.exp (-(2/3)*Y)≤Real.exp (-(L/2)*E 0):=by
    apply Real.exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_left hEt.1 hL.le
    dsimp [Y]
    linarith only [H]
  have hm₁:= (first_gap_moment_le Y).trans (mul_le_mul_of_nonneg_left hshort (by positivity))
  have hm₃:= (third_gap_moment_le hY).trans (mul_le_mul_of_nonneg_left hshort (by positivity))
  rw [hD.deriv,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_neg,
    abs_of_nonneg (mul_nonneg hr0 hL.le)]
  calc
    _≤Real.exp (-(r*L)*E t)*(r*L*(K*E t*(a+b*(E t)^2))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((htvar ht).trans hpow) (by positivity)) (by positivity)
    _≤Real.exp (-Y)*(r*L*(K*E t*(a+b*(E t)^2))):=
      mul_le_mul_of_nonneg_right hpre (by positivity)
    _=r*K*(a*(Y*Real.exp (-Y))+(b/L^2)*(Y^3*Real.exp (-Y))):=by
      dsimp [Y]
      field_simp [hL.ne']
    _≤r*K*(a*((3*Real.exp (-1))*Real.exp (-(L/2)*E 0))+
        (b/L^2)*((9*Real.exp (-1))^3*Real.exp (-(L/2)*E 0))):=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm₁ ha)
        (mul_le_mul_of_nonneg_left hm₃ (by positivity))) (by positivity)
    _=_:=by unfold spectralVariationCoefficient;ring

end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse
