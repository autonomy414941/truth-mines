/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonFirstMoment
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledNewtonSplitBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialConvolution
import Mathlib.Tactic

/-! # The planar logarithmic fundamental solution on compact smooth tests

The actual logarithmic Green identity and actual first-moment flux
identity respectively give the distributional Laplacian and gradient.
The additive normalization radius is arbitrary and positive. The
gradient proof uses radial Fubini, not a differentiability assertion
at the singular center of the logarithm.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def planarGamma (R:ℝ)(x:Plane):ℝ:= -diskLog R x / surfaceMass

def planarGammaPartial (i:Fin 2)(x:Plane):ℝ:=
  x i / ‖x‖^2 / surfaceMass

theorem planarGamma_measurable (R:ℝ):Measurable (planarGamma R):=by
  unfold planarGamma diskLog
  fun_prop

theorem planarGammaPartial_measurable (i:Fin 2):Measurable (planarGammaPartial i):=by
  unfold planarGammaPartial
  fun_prop

theorem planarGammaPartial_abs_le (i:Fin 2)(x:Plane):
    |planarGammaPartial i x|≤surfaceMass⁻¹*‖x‖⁻¹:=by
  by_cases hx:x=0
  · subst x;simp [planarGammaPartial]
  have h:0<‖x‖:=norm_pos_iff.mpr hx
  unfold planarGammaPartial
  rw [abs_div,abs_div,abs_of_pos surfaceMass_pos,abs_of_pos (sq_pos_of_pos h)]
  have H:|x i|≤‖x‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  calc
    _≤‖x‖/‖x‖^2/surfaceMass:=div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right H (sq_nonneg _)) surfaceMass_pos.le
    _=_:=by field_simp

private theorem planarGamma_change_radius {R Q:ℝ}(hR:0<R)(hQ:0<Q){x:Plane}(hx:x≠0):
    planarGamma R x= -diskLog Q x/surfaceMass+ (Real.log Q-Real.log R)/surfaceMass:=by
  unfold planarGamma diskLog
  rw [Real.log_div hR.ne' (norm_ne_zero_iff.mpr hx),
    Real.log_div hQ.ne' (norm_ne_zero_iff.mpr hx)]
  ring

theorem planarGamma_locallyIntegrable {R:ℝ}(hR:0<R):
    LocallyIntegrable (planarGamma R) volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨Q,hQ,hKB⟩:=hK.isBounded.exists_pos_norm_lt
  have hI:IntegrableOn (fun x:Plane=> -diskLog Q x/surfaceMass+
      (Real.log Q-Real.log R)/surfaceMass) (ball 0 Q):=
    ((diskLog_integrableOn hQ).neg.div_const _).add (integrableOn_const measure_ball_lt_top.ne)
  have hI':IntegrableOn (planarGamma R) (ball (0:Plane) Q):=by
    apply hI.congr
    filter_upwards [ae_restrict_of_ae ((volume:Measure Plane).ae_ne 0)] with x hx
    exact (planarGamma_change_radius hR hQ hx).symm
  exact hI'.mono_set (fun x hx=>mem_ball_zero_iff.mpr (hKB x hx))

private theorem planar_compact_integral_partial_zero {φ:Plane→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ)(i:Fin 2):
    (∫x,partialDeriv i φ x)=0:=by
  obtain ⟨Q,hQ,hQB⟩:=hc.isCompact.isBounded.exists_pos_norm_lt
  have hT:IsSmoothTestOn (tsupport φ) φ:=⟨hφ,hc,subset_rfl⟩
  have hP:∀x,Q≤‖x‖→partialDeriv i φ x=0:=fun x hx=>
    (hT.partialDeriv_test i).eq_zero_of_notMem (fun H=>not_lt.mpr hx (hQB x H))
  have E:(ball (0:Plane) Q).indicator (partialDeriv i φ)=partialDeriv i φ:=by
    funext x;by_cases hx:x∈ball (0:Plane) Q
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hP x (le_of_not_gt (fun h=>hx (mem_ball_zero_iff.mpr h)))]
  rw [←E,integral_indicator measurableSet_ball,←sphere_coord_mul_eq_integral_partial hφ i hQ]
  unfold sphereIntegral
  have H:(fun w:UnitSphere 2=>(Q•(w:Plane)) i*φ (Q•(w:Plane)))=fun _=>0:=by
    funext w
    have hw:‖(w:Plane)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
    have hz:φ (Q•(w:Plane))=0:=hT.eq_zero_of_notMem (fun H=>by
      have HH:=hQB _ H
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hQ,hw,mul_one] at HH
      exact lt_irrefl _ HH)
    rw [hz,mul_zero]
  rw [H];simp

private theorem planar_compact_integral_laplacian_zero {φ:Plane→ℝ}
    (hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ):(∫x,Δ φ x)=0:=by
  have hT:IsSmoothTestOn (tsupport φ) φ:=⟨hφ,hc,subset_rfl⟩
  simp_rw [euclidean_laplacian_eq_sum hφ]
  rw [integral_finsetSum]
  · simp [planar_compact_integral_partial_zero (partialDeriv_smooth hφ _)
      (hT.partialDeriv_test _).2.1]
  · intro i hi
    exact (partialDeriv_smooth (partialDeriv_smooth hφ i) i).continuous.integrable_of_hasCompactSupport
      ((hT.partialDeriv_test i).partialDeriv_test i).2.1

private theorem compact_test_log_pairing {R Q:ℝ}(hR:0<R)(hQ:0<Q)
    (f:Plane→ℝ)(hf:Continuous f)(hvan:∀x,Q≤‖x‖→f x=0):
    Integrable (fun x=>planarGamma R x*f x) ∧
      (∫ x,planarGamma R x*f x)=
        -(∫ x in ball (0:Plane) Q,f x*diskLog Q x)/surfaceMass+
          ((Real.log Q-Real.log R)/surfaceMass)*(∫x,f x):=by
  have hI:IntegrableOn (fun x=>f x*diskLog Q x) (ball (0:Plane) Q):=
    continuous_mul_diskLog_integrableOn hQ hf
  have hF:IntegrableOn f (ball (0:Plane) Q):=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hB:IntegrableOn (fun x=> -(f x*diskLog Q x)/surfaceMass+
      ((Real.log Q-Real.log R)/surfaceMass)*f x) (ball (0:Plane) Q):=
    (hI.neg.div_const _).add (hF.const_mul _)
  have E:(fun x=>planarGamma R x*f x)=ᵐ[volume.restrict (ball (0:Plane) Q)]
      fun x=> -(f x*diskLog Q x)/surfaceMass+((Real.log Q-Real.log R)/surfaceMass)*f x:=by
    filter_upwards [ae_restrict_of_ae ((volume:Measure Plane).ae_ne 0)] with x hx
    rw [planarGamma_change_radius hR hQ hx]
    ring
  have hInd(g:Plane→ℝ):(ball (0:Plane) Q).indicator (fun x=>g x*f x)=(fun x=>g x*f x):=by
    funext x;by_cases hx:x∈ball (0:Plane) Q
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hvan x (le_of_not_gt (fun h=>hx (mem_ball_zero_iff.mpr h))),mul_zero]
  refine ⟨(hInd (planarGamma R)) ▸ ((integrable_indicator_iff measurableSet_ball).mpr (hB.congr E.symm)),?_⟩
  have hI':IntegrableOn (fun x=> -(f x*diskLog Q x)/surfaceMass) (ball (0:Plane) Q):= hI.neg.div_const _
  rw [←hInd (planarGamma R),integral_indicator measurableSet_ball,integral_congr_ae E,
    integral_add hI' (hF.const_mul _),integral_div,integral_neg,integral_const_mul]
  have HF:(∫x,f x)=∫ x in ball (0:Plane) Q,f x:=by
    have H:=hInd (fun _=>1)
    simp only [one_mul] at H
    calc
      _ = ∫x,(ball (0:Plane) Q).indicator f x:=congrArg (integral volume) H.symm
      _ = _:=integral_indicator measurableSet_ball
  rw [HF]

theorem planarGamma_distribution_identity {R:ℝ}(hR:0<R)
    (φ:Plane→ℝ)(hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ):
    Integrable (fun x=>planarGamma R x*Δ φ x) ∧
      (∫x,planarGamma R x*Δ φ x)=φ 0:=by
  obtain ⟨Q,hQ,hQB⟩:=hc.isCompact.isBounded.exists_pos_norm_lt
  have hT:IsSmoothTestOn (tsupport φ) φ:=⟨hφ,hc,subset_rfl⟩
  have hLap0(x:Plane)(hx:Q≤‖x‖):Δ φ x=0:=by
    rw [euclidean_laplacian_eq_sum hφ]
    exact Finset.sum_eq_zero fun i _=>((hT.partialDeriv_test i).partialDeriv_test i).eq_zero_of_notMem
      (fun H=>not_lt.mpr hx (hQB x H))
  have hL:=compact_test_log_pairing hR hQ (Δ φ) (laplacian_continuous hφ) hLap0
  refine ⟨hL.1,?_⟩
  have hS:sphereIntegral φ Q=0:=by
    unfold sphereIntegral
    have H:(fun w:UnitSphere 2=>φ (Q•(w:Plane)))=fun _=>0:=by
      funext w
      apply hT.eq_zero_of_notMem
      intro H
      have HH:=hQB _ H
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hQ,
        show ‖(w:Plane)‖=1 by simpa only [mem_sphere,dist_zero_right] using w.property,mul_one] at HH
      exact lt_irrefl _ HH
    simp [H]
  rw [hL.2,planar_compact_integral_laplacian_zero hφ hc,mul_zero,add_zero,
    ←sphereIntegral_sub_center_eq_log hφ hQ,hS]
  field_simp [surfaceMass_pos.ne']
  ring


/-- The first derivative of the actual logarithmic fundamental solution
as a distribution; the finite radius is solely a support bound. -/
theorem planarGamma_partial_distribution_identity {R:ℝ}(hR:0<R)
    (φ:Plane→ℝ)(hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ)(i:Fin 2):
    Integrable (fun x=>planarGammaPartial i x*φ x) ∧
      (∫ x,planarGamma R x*partialDeriv i φ x)=
        -(∫ x,planarGammaPartial i x*φ x):=by
  obtain ⟨Q,hQ,hQB⟩:=hc.isCompact.isBounded.exists_pos_norm_lt
  have hT:IsSmoothTestOn (tsupport φ) φ:=⟨hφ,hc,subset_rfl⟩
  have hP(x:Plane)(hx:Q≤‖x‖):partialDeriv i φ x=0:=
    (hT.partialDeriv_test i).eq_zero_of_notMem (fun H=>not_lt.mpr hx (hQB x H))
  have hL:=compact_test_log_pairing hR hQ (partialDeriv i φ)
    (partialDeriv_smooth hφ i).continuous hP
  rw [planar_compact_integral_partial_zero hφ hc i,mul_zero,add_zero] at hL
  let J:=fun x=>planarGammaPartial i x*φ x
  have hI0:IntegrableOn (fun x:Plane=>‖x‖⁻¹*|φ x|) (ball 0 Q):=by
    simpa using greenInvGradient_integrable (p:=0) hQ hφ.continuous.abs (0:Plane)
  have hM:IntegrableOn J (ball 0 Q):=by
    apply (hI0.const_mul surfaceMass⁻¹).mono'
    · exact ((planarGammaPartial_measurable i).mul hφ.continuous.measurable).aestronglyMeasurable
    · filter_upwards with x
      change ‖planarGammaPartial i x*φ x‖≤surfaceMass⁻¹*(‖x‖⁻¹*|φ x|)
      rw [Real.norm_eq_abs,abs_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (planarGammaPartial_abs_le i x) (abs_nonneg _)
  have hInd:(ball (0:Plane) Q).indicator J=J:=by
    funext x
    by_cases hx:x∈ball (0:Plane) Q
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      unfold J
      rw [hT.eq_zero_of_notMem (fun H=>hx (mem_ball_zero_iff.mpr (hQB x H))),mul_zero]
  have hI:Integrable J:=hInd ▸ (integrable_indicator_iff measurableSet_ball).mpr hM
  refine ⟨hI,?_⟩
  have HS(t:ℝ)(ht:0<t):t*sphereIntegral J t=
      sphereIntegral (fun x:Plane=>x i*φ x) t/t/surfaceMass:=by
    have E:sphereIntegral J t=sphereIntegral (fun x:Plane=>x i*φ x) t/t^2/surfaceMass:=by
      unfold sphereIntegral
      rw [←integral_div,←integral_div]
      apply integral_congr_ae
      filter_upwards with w
      have hw:‖(w:Plane)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
      unfold J planarGammaPartial
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,hw,mul_one]
      ring
    rw [E]
    field_simp
  have Hvan(t:ℝ)(ht:Q≤t):sphereIntegral J t=0:=by
    unfold sphereIntegral
    have E:(fun w:UnitSphere 2=>J (t•(w:Plane)))=fun _=>0:=by
      funext w
      unfold J
      have hw:‖(w:Plane)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
      have H:φ (t•(w:Plane))=0:=hT.eq_zero_of_notMem (fun H=>by
        have HH:=hQB _ H
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hQ.le.trans ht),hw,mul_one] at HH
        exact not_lt.mpr ht HH)
      rw [H,mul_zero]
    rw [E];simp
  have Hrad:(∫x,J x)=(∫ t in Ioo (0:ℝ) Q,sphereIntegral (fun x:Plane=>x i*φ x) t/t)/surfaceMass:=by
    rw [integral_polar (n:=2) (by decide) hI,←integral_div,
      ←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht:0<t
    · rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
      by_cases htQ:t<Q
      · rw [indicator_of_mem (show t∈Ioo (0:ℝ) Q from ⟨ht,htQ⟩)]
        simpa using HS t ht
      · rw [indicator_of_notMem (show t∉Ioo (0:ℝ) Q from fun h=>htQ h.2),
          Hvan t (le_of_not_gt htQ),mul_zero]
    · rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from ht),
        indicator_of_notMem (show t∉Ioo (0:ℝ) Q from fun h=>ht h.1)]
  have Hrad2:(∫ t in Ioo (0:ℝ) Q,sphereIntegral (fun x:Plane=>x i*φ x) t/t)=
      ∫ x in ball (0:Plane) Q,partialDeriv i φ x*diskLog Q x:=by
    rw [←radialMass_integral_eq_log hQ (partialDeriv_smooth hφ i).continuous]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change sphereIntegral (fun x:Plane=>x i*φ x) t/t=_
    rw [sphere_coord_mul_eq_integral_partial hφ i ht.1]
  rw [Hrad2] at Hrad
  rw [hL.2,show (∫ x,planarGammaPartial i x*φ x)=∫x,J x from rfl,Hrad]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
