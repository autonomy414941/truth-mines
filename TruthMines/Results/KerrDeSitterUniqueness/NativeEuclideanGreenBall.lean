/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanRadialPowers
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitLayerCake
import Mathlib.Tactic

/-! # General-dimensional center Green representation

The value formula in a Euclidean ball follows from the exact sphere
flux identity and signed radial Fubini. The Newton singularity is
integrable in every indicated dimension; the center is the true
Lebesgue-null singleton. This is the unweighted Green value formula.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem euclidean_sphereIntegral_zero {n:ℕ}(u:Euclidean n→ℝ):
    sphereIntegral u 0=euclideanSurfaceMass n*u 0:=by
  simp [sphereIntegral,euclideanSurfaceMass,smul_eq_mul,mul_comm]

theorem euclidean_sphereIntegral_sub_center_eq_radial {n:ℕ}(hn:0<n)
    {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u){R:ℝ}(hR:0<R):
    sphereIntegral u R-euclideanSurfaceMass n*u 0=
      ∫ t in Ioo (0:ℝ) R,(∫ x in ball (0:Euclidean n) t,Δ u x)/t^(n-1):=by
  let g:=fun t:ℝ=>∫ w:UnitSphere n,fderiv ℝ u (t•(w:Euclidean n)) w ∂surfaceMeasure n
  have hg:Continuous g:=by
    unfold g
    rw [←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact (((hu.continuous_fderiv (by simp)).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    · simp
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>hasDerivAt_sphereIntegral (hu.of_le (by simp)) t) (hg.intervalIntegrable 0 R)
  rw [euclidean_sphereIntegral_zero] at H
  rw [←H,intervalIntegral.integral_of_le hR.le,←setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact (hasDerivAt_sphereIntegral (hu.of_le (by simp)) t).unique
    (euclidean_sphereIntegral_derivative hn hu ht.1)

/-- The Green kernel multiplied by the actual sphere area. Its
ambient dimension is p+2, with p positive. -/
def euclideanBallGreen (p:ℕ)(R:ℝ)(x:Euclidean (p+2)):ℝ:=
  if x=0 then 0 else ((‖x‖^p)⁻¹-(R^p)⁻¹)/(p:ℝ)

theorem euclideanBallGreen_nonneg {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)
    {x:Euclidean (p+2)}(hx:x∈ball 0 R):
    0≤euclideanBallGreen p R x:=by
  by_cases h0:x=0
  · simp [euclideanBallGreen,h0]
  rw [euclideanBallGreen,ite_eq_right h0]
  have hp':0<(p:ℝ):=by exact_mod_cast hp
  have hnorm:0<‖x‖:=norm_pos_iff.mpr h0
  exact div_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (by positivity) (by positivity)).2
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le p))) hp'.le

theorem euclideanBallGreen_le_inv {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)(x:Euclidean (p+2)):
    euclideanBallGreen p R x≤((‖x‖^p)⁻¹)/(p:ℝ):=by
  have hp':0≤(p:ℝ):=Nat.cast_nonneg _
  by_cases hx:x=0
  · simp [euclideanBallGreen,hx,hp.ne']
  rw [euclideanBallGreen,ite_eq_right hx]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (inv_nonneg.mpr (pow_nonneg hR.le _))) hp'

private theorem invNormPow_integrableOn_ball {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R):
    IntegrableOn (fun x:Euclidean (p+2)=>(‖x‖^p)⁻¹) (ball 0 R):=by
  have H:Integrable (radialPower (n:=p+2) (Ioo 0 R) (-(p:ℝ))) :=
    (radialPower_inner (n:=p+2) (by omega) hR (by push_cast;linarith)).1
  apply H.integrableOn.congr_fun _ measurableSet_ball
  intro x hx
  by_cases h0:x=0
  · simp [h0,radialPower,hp.ne']
  · unfold radialPower
    rw [indicator_of_mem (show ‖x‖∈Ioo 0 R from
      ⟨norm_pos_iff.mpr h0,mem_ball_zero_iff.mp hx⟩),Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]

theorem continuous_mul_euclideanBallGreen_integrable {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)
    {f:Euclidean (p+2)→ℝ}(hf:Continuous f):
    IntegrableOn (fun x=>f x*euclideanBallGreen p R x) (ball 0 R):=by
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:Euclidean (p+2)) R).exists_bound_of_continuousOn hf.continuousOn
  apply ((invNormPow_integrableOn_ball hp hR).const_mul (max M 0/(p:ℝ))).mono'
  · exact (hf.measurable.mul (by
      unfold euclideanBallGreen
      apply Measurable.ite (measurableSet_singleton _) measurable_const
      exact (((continuous_norm.measurable.pow_const _).inv.sub measurable_const).div_const _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (euclideanBallGreen_nonneg hp hR hx)]
    have hB:|f x|≤max M 0:=by simpa only [Real.norm_eq_abs] using
      (hM x (ball_subset_closedBall hx)).trans (le_max_left M 0)
    calc
      _≤max M 0*euclideanBallGreen p R x:=mul_le_mul_of_nonneg_right hB (euclideanBallGreen_nonneg hp hR hx)
      _≤max M 0*((‖x‖^p)⁻¹/(p:ℝ)):=mul_le_mul_of_nonneg_left
        (euclideanBallGreen_le_inv hp hR x) (le_max_right _ _)
      _=_:=by ring

private theorem tail_inter {d R:ℝ}(hd:0<d):Ioi d∩Ioo 0 R=Ioo d R:=by
  ext t
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hd.trans h.1,h.2⟩⟩

private theorem tail_integrable (p:ℕ){d R:ℝ}(hd:0<d)(c:ℝ):
    IntegrableOn (fun t:ℝ=>if d<t then c/t^(p+1) else 0) (Ioo 0 R):=by
  rw [show (fun t:ℝ=>if d<t then c/t^(p+1) else 0)=
    (Ioi d).indicator (fun t=>c*(t^(p+1))⁻¹) by funext t; simp [indicator,div_eq_mul_inv]]
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioi,IntegrableOn,Measure.restrict_restrict measurableSet_Ioi,tail_inter hd]
  apply (ContinuousOn.integrableOn_compact (K:=Icc d R) isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
  exact continuousOn_const.mul ((continuousOn_id.pow _).inv₀ fun t ht=>pow_ne_zero _ (hd.trans_le ht.1).ne')

private theorem integral_tail (p:ℕ)(hp:0<p){d R:ℝ}(hd:0<d)(h:d<R)(c:ℝ):
    (∫ t in Ioo (0:ℝ) R,if d<t then c/t^(p+1) else 0)=c*((d^p)⁻¹-(R^p)⁻¹)/(p:ℝ):=by
  rw [show (fun t:ℝ=>if d<t then c/t^(p+1) else 0)=
    (Ioi d).indicator (fun t=>c*(t^(p+1))⁻¹) by funext t; simp [indicator,div_eq_mul_inv],
    integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,tail_inter hd,
    integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le h.le]
  have E:(∫ t in d..R,(t^(p+1))⁻¹)=((d^p)⁻¹-(R^p)⁻¹)/(p:ℝ):=by
    have hp':(p:ℝ)≠0:=by exact_mod_cast hp.ne'
    have H:=layer_inverse_integral p hd h.le
    rw [show (fun t:ℝ=>(p:ℝ)/t^(p+1))=fun t=>(p:ℝ)*(t^(p+1))⁻¹ from rfl,
      intervalIntegral.integral_const_mul] at H
    exact (eq_div_iff hp').2 (by rw [mul_comm];exact H)
  rw [E]
  ring

/-- The exact signed Fubini radial Green mass identity, in every
dimension p+2 with p positive. -/
theorem euclidean_radialMass_eq_green {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)
    {f:Euclidean (p+2)→ℝ}(hf:Continuous f):
    (∫ t in Ioo (0:ℝ) R,(∫ x in ball (0:Euclidean (p+2)) t,f x)/t^(p+1))=
      ∫ x in ball (0:Euclidean (p+2)) R,f x*euclideanBallGreen p R x:=by
  let F:=fun z:Euclidean (p+2)×ℝ=>if ‖z.1‖<z.2 then f z.1/z.2^(p+1) else 0
  let μ:= (volume:Measure (Euclidean (p+2))).restrict (ball 0 R)
  let ν:= (volume:Measure ℝ).restrict (Ioo 0 R)
  have Fm:Measurable F:=(hf.measurable.comp measurable_fst |>.div (measurable_snd.pow_const _)).ite
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd) measurable_const
  have hx:∀ᵐ x ∂μ,x∈ball (0:Euclidean (p+2)) R ∧ x≠0:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure (Euclidean (p+2)))) measurableSet_ball,
      ae_restrict_of_ae ((volume:Measure (Euclidean (p+2))).ae_ne 0)] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  have hFi:Integrable F (μ.prod ν):=by
    rw [integrable_prod_iff Fm.aestronglyMeasurable]
    refine ⟨?_,?_⟩
    · filter_upwards [hx] with x hx'
      exact tail_integrable p (norm_pos_iff.mpr hx'.2) (f x)
    · have E:(fun x=>∫ t,‖F (x,t)‖ ∂ν)=ᵐ[μ] fun x=>|f x| *euclideanBallGreen p R x:=by
        filter_upwards [hx] with x hx'
        change (∫ t in Ioo (0:ℝ) R,‖F (x,t)‖)=_
        rw [show (∫ t in Ioo (0:ℝ) R,‖F (x,t)‖)=
          ∫ t in Ioo (0:ℝ) R,if ‖x‖<t then |f x|/t^(p+1) else 0 by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          by_cases hxt:‖x‖<t <;> simp [F,hxt,Real.norm_eq_abs,abs_of_pos ht.1]]
        rw [integral_tail p hp (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1),
          euclideanBallGreen,ite_eq_right hx'.2]
        ring
      exact (continuous_mul_euclideanBallGreen_integrable hp hR hf.abs).congr E.symm
  calc
    _=∫ t,∫ x,F (x,t) ∂μ ∂ν:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change (∫ x in ball (0:Euclidean (p+2)) t,f x)/t^(p+1)=∫ x in ball (0:Euclidean (p+2)) R,F (x,t)
      rw [show (fun x=>F (x,t))=(ball (0:Euclidean (p+2)) t).indicator (fun x=>f x/t^(p+1)) by
        funext x;simp [F,indicator],
        integral_indicator measurableSet_ball,Measure.restrict_restrict_of_subset (ball_subset_ball ht.2.le),
        integral_div]
    _=∫ x,∫ t,F (x,t) ∂ν ∂μ:=(integral_integral_swap hFi).symm
    _=_:=by
      apply integral_congr_ae
      filter_upwards [hx] with x hx'
      change (∫ t in Ioo (0:ℝ) R,if ‖x‖<t then f x/t^(p+1) else 0)=_
      rw [integral_tail p hp (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1),
        euclideanBallGreen,ite_eq_right hx'.2]
      ring

/-- The ball-center value formula. Division by the true sphere area
gives its normalized mean/Green representation. -/
theorem euclidean_sphereIntegral_sub_center_eq_green {p:ℕ}(hp:0<p)
    {u:Euclidean (p+2)→ℝ}(hu:ContDiff ℝ ∞ u){R:ℝ}(hR:0<R):
    sphereIntegral u R-euclideanSurfaceMass (p+2)*u 0=
      ∫ x in ball (0:Euclidean (p+2)) R,Δ u x*euclideanBallGreen p R x:=by
  rw [euclidean_sphereIntegral_sub_center_eq_radial (by omega) hu hR,
    show p+2-1=p+1 by omega,euclidean_radialMass_eq_green hp hR (euclidean_laplacian_smooth hu).continuous]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
