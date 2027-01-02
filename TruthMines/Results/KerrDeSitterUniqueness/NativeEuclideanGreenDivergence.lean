/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenLocalBall
import Mathlib.Tactic

/-! # Exact divergence contribution to the ball-center Green formula

Combine signed radial Green Fubini, the genuine ball divergence theorem,
and polar integration of the integrable radial normal flux. This is
the singular Green integration by parts without a boundary term.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def euclideanGreenNormalFlux {p:ℕ}(F:Euclidean (p+2)→Euclidean (p+2))
    (c x:Euclidean (p+2)):ℝ:=
  (‖x-c‖^(p+1))⁻¹*⟪F x,‖x-c‖⁻¹ • (x-c)⟫

theorem euclideanGreenNormalFlux_abs_le {p:ℕ}(F:Euclidean (p+2)→Euclidean (p+2))
    (c x:Euclidean (p+2)):
    |euclideanGreenNormalFlux F c x|≤(‖x-c‖^(p+1))⁻¹*‖F x‖:=by
  have hn:‖‖x-c‖⁻¹ • (x-c)‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h:‖x-c‖=0
    · rw [h,inv_zero,zero_mul];norm_num
    · rw [inv_mul_cancel₀ h]
  unfold euclideanGreenNormalFlux
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn))
    (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))

private theorem greenInvGradient_integrable_zero {p:ℕ}{r:ℝ}(hr:0<r)
    {f:Euclidean (p+2)→ℝ}(hf:Continuous f):
    IntegrableOn (fun x=>(‖x‖^(p+1))⁻¹*f x) (ball 0 r):=by
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:Euclidean (p+2)) r).exists_bound_of_continuousOn hf.continuousOn
  let b:ℝ:=-((p+1:ℕ):ℝ)
  have hb:0<((p+2:ℕ):ℝ)+b:=by dsimp[b];push_cast;linarith
  have hi:Integrable (radialPower (n:=p+2) (Ioo 0 r) b):=(radialPower_inner (by omega) hr hb).1
  apply (hi.integrableOn.const_mul (max M 0)).mono'
  · exact (((continuous_norm.measurable.pow_const _).inv).mul hf.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hF:|f x|≤max M 0:=by
      simpa only [Real.norm_eq_abs] using (hM x (ball_subset_closedBall hx)).trans (le_max_left M 0)
    have E:(‖x‖^(p+1))⁻¹=radialPower (Ioo 0 r) b x:=by
      by_cases h0:x=0
      · subst x
        simp [radialPower]
      · rw [radialPower,indicator_of_mem (show ‖x‖∈Ioo 0 r from ⟨norm_pos_iff.mpr h0,mem_ball_zero_iff.mp hx⟩)]
        dsimp [b]
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),E]
    exact (mul_le_mul_of_nonneg_left hF (radialPower_nonneg _ _ _)).trans_eq (mul_comm _ _)

theorem euclideanGreenNormalFlux_integrable_zero {p:ℕ}{r:ℝ}(hr:0<r)
    {F:Euclidean (p+2)→Euclidean (p+2)}(hF:Continuous F):
    IntegrableOn (euclideanGreenNormalFlux F 0) (ball 0 r):=by
  have hi:=greenInvGradient_integrable_zero hr hF.norm
  apply hi.mono'
  · unfold euclideanGreenNormalFlux
    exact (by fun_prop : Measurable (fun x:Euclidean (p+2)=>
      (‖x-0‖^(p+1))⁻¹*⟪F x,‖x-0‖⁻¹ • (x-0)⟫)).aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,sub_zero] using euclideanGreenNormalFlux_abs_le F 0 x

private theorem euclidean_divergence_continuous {n:ℕ}
    {F:Euclidean n→Euclidean n}(hF:ContDiff ℝ ∞ F):Continuous (coordDiv F):=by
  rw [show coordDiv F=fun x=>∑i:Fin n,partialDeriv i (fun y=>F y i) x from
    funext fun x=>coordDiv_eq_sum_partial (hF.differentiable (by simp) x)]
  exact continuous_finsetSum _ fun i _=>
    (((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem green_flux_polar_zero {p:ℕ}{r:ℝ}(hr:0<r)
    {F:Euclidean (p+2)→Euclidean (p+2)}(hF:Continuous F):
    (∫ x in ball (0:Euclidean (p+2)) r,euclideanGreenNormalFlux F 0 x)=
      ∫ t in Ioo (0:ℝ) r,∫ w:UnitSphere (p+2),⟪F (t•(w:Euclidean (p+2))),w⟫
        ∂surfaceMeasure (p+2):=by
  let f:=(ball (0:Euclidean (p+2)) r).indicator (euclideanGreenNormalFlux F 0)
  have hf:Integrable f:=(integrable_indicator_iff measurableSet_ball).2
    (euclideanGreenNormalFlux_integrable_zero hr hF)
  rw [←integral_indicator measurableSet_ball,integral_polar (by omega) hf]
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht:0<t
  · rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
    by_cases htr:t<r
    · rw [indicator_of_mem (show t∈Ioo (0:ℝ) r from ⟨ht,htr⟩),
        show p+2-1=p+1 by omega]
      have E(w:UnitSphere (p+2)):f (t•(w:Euclidean (p+2)))=
          (t^(p+1))⁻¹*⟪F (t•(w:Euclidean (p+2))),w⟫:=by
        have hw:‖(w:Euclidean (p+2))‖=1:=by simp
        have hn:‖t•(w:Euclidean (p+2))‖=t:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,hw,mul_one]
        unfold f
        rw [indicator_of_mem (mem_ball_zero_iff.mpr (hn.symm ▸ htr))]
        unfold euclideanGreenNormalFlux
        rw [sub_zero,hn,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      unfold sphereIntegral
      simp_rw [E,integral_const_mul]
      rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_mul]
    · rw [indicator_of_notMem (fun h:t∈Ioo 0 r=>htr h.2)]
      have E(w:UnitSphere (p+2)):f (t•(w:Euclidean (p+2)))=0:=by
        unfold f
        apply indicator_of_notMem
        have hw:‖(w:Euclidean (p+2))‖=1:=by simp
        rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hw,mul_one]
        exact htr
      simp [sphereIntegral,E]
  · rw [indicator_of_notMem (fun h:t∈Ioi (0:ℝ)=>ht h),
      indicator_of_notMem (fun h:t∈Ioo 0 r=>ht h.1)]

theorem euclidean_ballGreen_divergence_zero {p:ℕ}(hp:0<p){r:ℝ}(hr:0<r)
    {F:Euclidean (p+2)→Euclidean (p+2)}(hF:ContDiff ℝ ∞ F):
    (∫ x in ball (0:Euclidean (p+2)) r,coordDiv F x*euclideanBallGreen p r x)=
      ∫ x in ball (0:Euclidean (p+2)) r,euclideanGreenNormalFlux F 0 x:=by
  rw [←euclidean_radialMass_eq_green hp hr (euclidean_divergence_continuous hF),
    green_flux_polar_zero hr hF.continuous]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change (∫ x in ball (0:Euclidean (p+2)) t,coordDiv F x)/t^(p+1)=_
  rw [integral_ball_div_eq_flux (by omega) hF ht.1]
  unfold sphereFlux
  rw [show p+2-1=p+1 by omega,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.1.ne')]
  apply integral_congr_ae
  filter_upwards with w
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_trivial]
  ring

theorem euclideanGreenNormalFlux_integrable {p:ℕ}{r:ℝ}(hr:0<r)
    {F:Euclidean (p+2)→Euclidean (p+2)}(hF:Continuous F)(c:Euclidean (p+2)):
    IntegrableOn (euclideanGreenNormalFlux F c) (ball c r):=by
  have hs:Continuous (fun x=>F (x+c)):=hF.comp (continuous_id.add continuous_const)
  have hi:=euclideanGreenNormalFlux_integrable_zero (p:=p) hr hs
  have E:(fun x=>euclideanGreenNormalFlux F c (x+c))=
      euclideanGreenNormalFlux (fun x=>F (x+c)) 0:=by
    funext x
    simp [euclideanGreenNormalFlux]
  rw [←E] at hi
  rw [←integrable_indicator_iff measurableSet_ball] at hi ⊢
  have H:((ball (0:Euclidean (p+2)) r).indicator (fun x=>euclideanGreenNormalFlux F c (x+c)))=
    ((ball c r).indicator (euclideanGreenNormalFlux F c))∘(fun x=>x+c):=by
    funext x
    simp [indicator,mem_ball,dist_eq_norm]
  rw [H] at hi
  exact ((measurePreserving_add_right (volume:Measure (Euclidean (p+2))) c).integrable_comp_emb
    (Homeomorph.addRight c).measurableEmbedding).1 hi

private theorem coordDiv_translate {n:ℕ}{F:Euclidean n→Euclidean n}
    (hF:ContDiff ℝ ∞ F)(c x:Euclidean n):
    coordDiv (fun y=>F (y+c)) x=coordDiv F (x+c):=by
  have hs:ContDiff ℝ ∞ (fun y=>F (y+c)):=hF.comp (contDiff_id.add contDiff_const)
  rw [coordDiv_eq_sum_partial (hs.differentiable (by simp) x),
    coordDiv_eq_sum_partial (hF.differentiable (by simp) (x+c))]
  apply Finset.sum_congr rfl
  intro i _
  exact partialDeriv_comp_add_right (k:=i) (f:=fun y=>F y i) c x

/-- Actual Green integration by parts, at any center. The normal
flux has the sign of the outward radial unit vector. -/
theorem euclidean_ballGreen_divergence {p:ℕ}(hp:0<p){r:ℝ}(hr:0<r)
    {F:Euclidean (p+2)→Euclidean (p+2)}(hF:ContDiff ℝ ∞ F)(c:Euclidean (p+2)):
    (∫ x in ball c r,coordDiv F x*euclideanBallGreen p r (x-c))=
      ∫ x in ball c r,euclideanGreenNormalFlux F c x:=by
  have hs:ContDiff ℝ ∞ (fun x=>F (x+c)):=hF.comp (contDiff_id.add contDiff_const)
  have H:=euclidean_ballGreen_divergence_zero hp hr hs
  rw [←euclidean_integral_ball_translate (fun x=>coordDiv F x*euclideanBallGreen p r (x-c)) c r,
    ←euclidean_integral_ball_translate (euclideanGreenNormalFlux F c) c r]
  simpa only [coordDiv_translate hF,add_sub_cancel_right,euclideanGreenNormalFlux,sub_zero] using H


private theorem integrableOn_ball_from_translate {n:ℕ}{r:ℝ}
    {f:Euclidean n→ℝ}{c:Euclidean n}
    (hf:IntegrableOn (fun x=>f (x+c)) (ball 0 r)):IntegrableOn f (ball c r):=by
  rw [←integrable_indicator_iff measurableSet_ball] at hf ⊢
  have H:((ball (0:Euclidean n) r).indicator (fun x=>f (x+c)))=
      ((ball c r).indicator f)∘(fun x=>x+c):=by
    funext x
    simp [indicator,mem_ball,dist_eq_norm]
  rw [H] at hf
  exact ((measurePreserving_add_right (volume:Measure (Euclidean n)) c).integrable_comp_emb
    (Homeomorph.addRight c).measurableEmbedding).1 hf

theorem greenInvGradient_integrable {p:ℕ}{r:ℝ}(hr:0<r)
    {f:Euclidean (p+2)→ℝ}(hf:Continuous f)(c:Euclidean (p+2)):
    IntegrableOn (fun x=>(‖x-c‖^(p+1))⁻¹*f x) (ball c r):=by
  have hs:Continuous (fun x=>f (x+c)):=hf.comp (continuous_id.add continuous_const)
  apply integrableOn_ball_from_translate
  simpa only [add_sub_cancel_right] using greenInvGradient_integrable_zero hr hs

theorem continuous_mul_euclideanBallGreen_integrable_translate {p:ℕ}(hp:0<p){r:ℝ}(hr:0<r)
    {f:Euclidean (p+2)→ℝ}(hf:Continuous f)(c:Euclidean (p+2)):
    IntegrableOn (fun x=>f x*euclideanBallGreen p r (x-c)) (ball c r):=by
  have hs:Continuous (fun x=>f (x+c)):=hf.comp (continuous_id.add continuous_const)
  apply integrableOn_ball_from_translate
  simpa only [add_sub_cancel_right] using continuous_mul_euclideanBallGreen_integrable hp hr hs

/-- One-sided ball-center estimate for a divergence source. This is
the actual Green formula with its boundary mean and integrable
gradient kernel, retaining the lower bound on the signed Laplacian. -/
theorem euclidean_green_upper_of_divergence {p:ℕ}(hp:0<p){r:ℝ}(hr:0<r)
    (c:Euclidean (p+2))(u g:Euclidean (p+2)→ℝ)
    (F:Euclidean (p+2)→Euclidean (p+2))
    (hu:ContDiff ℝ ∞ u)(hF:ContDiff ℝ ∞ F)(hg:Continuous g)
    (hEq:∀x∈ball c r,coordDiv F x-g x≤Δ u x):
    euclideanSurfaceMass (p+2)*u c≤
      (∫ w:UnitSphere (p+2),|u (r•(w:Euclidean (p+2))+c)| ∂surfaceMeasure (p+2))+
      (∫ x in ball c r,g x*euclideanBallGreen p r (x-c))+
      ∫ x in ball c r,(‖x-c‖^(p+1))⁻¹*‖F x‖:=by
  have hGreen:=euclidean_local_green_value hp (u:=u) (c:=c)
    hr (show r<r+1 by linarith) hu.contDiffOn
  have hDi:=continuous_mul_euclideanBallGreen_integrable_translate hp hr
    (euclidean_divergence_continuous hF) c
  have hgi:=continuous_mul_euclideanBallGreen_integrable_translate hp hr hg c
  have hUi:=continuous_mul_euclideanBallGreen_integrable_translate hp hr
    (euclidean_laplacian_smooth hu).continuous c
  have hmon:(∫ x in ball c r,coordDiv F x*euclideanBallGreen p r (x-c))-
      (∫ x in ball c r,g x*euclideanBallGreen p r (x-c))≤
      ∫ x in ball c r,Δ u x*euclideanBallGreen p r (x-c):=by
    rw [←integral_sub hDi hgi]
    apply setIntegral_mono_on (hDi.sub hgi) hUi measurableSet_ball
    intro x hx
    change coordDiv F x*euclideanBallGreen p r (x-c)-
      g x*euclideanBallGreen p r (x-c)≤_
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right (hEq x hx)
      (euclideanBallGreen_nonneg hp hr (by simpa [mem_ball,dist_eq_norm] using hx))
  rw [euclidean_ballGreen_divergence hp hr hF c] at hmon
  have hK:=greenInvGradient_integrable hr hF.continuous.norm c
  have hFi:=euclideanGreenNormalFlux_integrable hr hF.continuous c
  have hFlux:-(∫ x in ball c r,euclideanGreenNormalFlux F c x)≤
      ∫ x in ball c r,(‖x-c‖^(p+1))⁻¹*‖F x‖:=by
    rw [←integral_neg]
    exact setIntegral_mono_on hFi.neg hK measurableSet_ball
      (fun x _=>(neg_le_abs _).trans (euclideanGreenNormalFlux_abs_le F c x))
  let v:=fun w:UnitSphere (p+2)=>u (r•(w:Euclidean (p+2))+c)
  have hv:Continuous v:=by unfold v;fun_prop
  have hS:(∫ w:UnitSphere (p+2),v w ∂surfaceMeasure (p+2))≤
      ∫ w:UnitSphere (p+2),|v w| ∂surfaceMeasure (p+2):=
    integral_mono (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hv.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun w=>le_abs_self _)
  change (∫ w:UnitSphere (p+2),v w ∂surfaceMeasure (p+2))-
    euclideanSurfaceMass (p+2)*u c= _ at hGreen
  change euclideanSurfaceMass (p+2)*u c≤
    (∫ w:UnitSphere (p+2),|v w| ∂surfaceMeasure (p+2))+
    (∫ x in ball c r,g x*euclideanBallGreen p r (x-c))+
    ∫ x in ball c r,(‖x-c‖^(p+1))⁻¹*‖F x‖
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
