/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generator-period Poincaré inequality

For the ordinary generator derivative the zero mean follows by
integrating the derivative of a periodic curvature component.
The elementary interval Poincaré estimate here uses the full
period squared (the sharp Fourier constant is unnecessary since
the Carleman weight parameter is chosen sufficiently small).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory intervalIntegral

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma generatorDerivative_mean_zero {f f' : ℝ→ℝ} {P:ℝ} (_hP:0<P)
    (hder:∀ v,HasDerivAt f (f' v) v) (hc:Continuous f')
    (hper:Function.Periodic f P) :
    ∫ v in (0:ℝ)..P,f' v=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>hder v)
    (hc.intervalIntegrable _ _),show f P=f 0 by simpa using hper 0,sub_self]

theorem generatorPeriod_poincare {f f' : ℝ→ℝ} {P:ℝ} (hP:0<P)
    (hder:∀ v,HasDerivAt f (f' v) v) (hc:Continuous f')
    (hmean:∫ v in (0:ℝ)..P,f v=0) :
    (∫ v in (0:ℝ)..P,(f v)^2)≤P^2*(∫ v in (0:ℝ)..P,(f' v)^2) := by
  let J:=∫ v in (0:ℝ)..P,|f' v|
  have hJ : 0≤J := intervalIntegral.integral_nonneg hP.le fun _ _=>abs_nonneg _
  have hf : Continuous f := continuous_iff_continuousAt.2 fun v=>(hder v).continuousAt
  have habs : Continuous (fun v=>|f' v|) := hc.abs
  have hdiff (v : ℝ) (hv:v∈Icc (0:ℝ) P) (w:ℝ) (hw:w∈Icc (0:ℝ) P) :
      |f v-f w|≤J := by
    by_cases hle:w≤v
    · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=v)
        (fun v _=>hder v) (hc.intervalIntegrable _ _)
      rw [←h]
      exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
        (intervalIntegral.integral_mono_interval hw.1 hle hv.2
          (ae_of_all _ (fun _=>abs_nonneg _)) (habs.intervalIntegrable _ _))
    · have hle' : v≤w := le_of_not_ge hle
      rw [abs_sub_comm]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=v) (b:=w)
        (fun v _=>hder v) (hc.intervalIntegrable _ _)
      rw [←h]
      exact (intervalIntegral.abs_integral_le_integral_abs hle').trans
        (intervalIntegral.integral_mono_interval hv.1 hle' hw.2
          (ae_of_all _ (fun _=>abs_nonneg _)) (habs.intervalIntegrable _ _))
  have hbound (v:ℝ) (hv:v∈Icc (0:ℝ) P) : |f v|≤J := by
    have hint : (∫ w in (0:ℝ)..P,f v-f w)=P*f v := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        hmean,sub_zero,intervalIntegral.integral_const]
      simp
    have h := (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) hP.le
      (f:=fun w=>f v-f w)).trans
      (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _=>J) hP.le
        ((continuous_const.sub hf).abs.intervalIntegrable _ _)
        intervalIntegrable_const (fun w hw=>hdiff v hv w hw))
    rw [hint,abs_mul,abs_of_pos hP,intervalIntegral.integral_const] at h
    simp only [sub_zero,smul_eq_mul] at h
    exact (mul_le_mul_iff_right₀ hP).mp h
  have h1 : (∫ v in (0:ℝ)..P,(f v)^2)≤P*J^2 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun v=>(f v)^2)
      (g:=fun _=>J^2) hP.le ((hf.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const (fun v hv=>by
        have hv' := hbound v hv
        nlinarith only [sq_abs (f v),mul_nonneg (sub_nonneg.mpr hv') (add_nonneg hJ (abs_nonneg (f v)))])
    simpa only [intervalIntegral.integral_const, sub_zero,smul_eq_mul] using h
  let b:=J/P
  have hsq : 0≤∫ v in (0:ℝ)..P,(|f' v|-b)^2 :=
    intervalIntegral.integral_nonneg hP.le fun _ _=>sq_nonneg _
  have he : (fun v=>(|f' v|-b)^2)=fun v=>(f' v)^2-2*b*|f' v|+b^2 := by
    funext v
    nlinarith only [sq_abs (f' v)]
  have ha : IntervalIntegrable (fun v=>(f' v)^2) volume 0 P := (hc.pow 2).intervalIntegrable _ _
  have hb' : IntervalIntegrable (fun v=>2*b*|f' v|) volume 0 P :=
    (continuous_const.mul habs).intervalIntegrable _ _
  have hc' : IntervalIntegrable (fun _=>b^2) volume 0 P := intervalIntegrable_const
  rw [he,intervalIntegral.integral_add (ha.sub hb') hc',
    intervalIntegral.integral_sub ha hb',
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hsq
  change 0≤(∫ v in (0:ℝ)..P,(f' v)^2)-2*b*J+(P-0)*b^2 at hsq
  have hb : P*b=J := by unfold b; field_simp [hP.ne']
  have h2 := mul_nonneg hP.le hsq
  have h3 : J^2≤P*(∫ v in (0:ℝ)..P,(f' v)^2) := by
    nlinarith only [h2, congrArg (fun z:ℝ=>z*J) hb,congrArg (fun z:ℝ=>z*(P*b)) hb]
  exact h1.trans (by
    have h:=mul_le_mul_of_nonneg_left h3 hP.le
    nlinarith only [h])

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

