/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularRegularMoments
import Mathlib.Tactic

/-! # Physical weighted derivative moment of the regular axial logarithm

The actual scaled meridian is mapped by a dilation and an affine
isometric reflection/translation. The ordinary image integral keeps
the correct two-dimensional Jacobian. The resulting estimate is
local to the admitted patch, not an unweighted global estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal ContDiff Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem scaledMeridian_integral_image {r:ℝ}(hr:0<r)
    (e:E₂≃ᵐ E₂)(he:MeasurePreserving e volume volume)
    {D:Set E₂}(hD:MeasurableSet D)(F:E₂→ℝ)
    (hI:IntegrableOn (fun z=>F (e (r•z))) D):
    let K:=(fun z=>e (r•z)) '' D
    MeasurableSet K ∧ IntegrableOn F K ∧
      (∫z in D,F (e (r•z)))=(r^2)⁻¹*(∫x in K,F x):=by
  let K:=(fun z=>e (r•z)) '' D
  have hEq:K=(fun x=>r⁻¹•e.symm x) ⁻¹' D:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change r⁻¹•e.symm (e (r•z))∈D
      rwa [e.symm_apply_apply,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    · intro hx
      refine ⟨r⁻¹•e.symm x,hx,?_⟩
      change e (r•(r⁻¹•e.symm x))=x
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,e.apply_symm_apply]
  have hK:MeasurableSet K:=by
    rw [hEq];exact hD.preimage (((r⁻¹) • ContinuousLinearMap.id ℝ E₂).continuous.measurable.comp e.symm.measurable)
  let G:=K.indicator F
  let P:=D.indicator (fun z=>F (e (r•z)))
  have EP:∀z:E₂,P z=G (e (r•z)):=by
    intro z
    have hh:e (r•z)∈K↔z∈D:=by
      rw [hEq]
      change r⁻¹•e.symm (e (r•z))∈D↔_
      rw [e.symm_apply_apply,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    by_cases hz:z∈D <;> simp [P,G,hz,hh]
  have HP:Integrable (fun z=>G (e (r•z))):=
    (hI.integrable_indicator hD).congr (Eventually.of_forall EP)
  have HGe:Integrable (G∘e):=by
    apply (HP.comp_smul (inv_ne_zero hr.ne')).congr
    filter_upwards with z
    change G (e (r•(r⁻¹•z)))=G (e z)
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have HG:Integrable G:=(he.integrable_comp_emb e.measurableEmbedding).1 HGe
  refine ⟨hK,integrable_indicator_iff hK |>.mp HG,?_⟩
  calc
    _=∫z:E₂,G (e (r•z)):=by rw [←integral_indicator hD];exact integral_congr_ae (Eventually.of_forall EP)
    _=(r^2)⁻¹*∫z:E₂,(G∘e) z:=by
      have H:=Measure.integral_comp_smul_of_nonneg volume (G∘e) r (hR:=hr.le)
      rw [show Module.finrank ℝ E₂=2 by simp,smul_eq_mul] at H
      exact H
    _=_:=by
      change (r^2)⁻¹*(∫z:E₂,G (e z))=_
      rw [he.integral_comp e.measurableEmbedding G]
      unfold G;rw [integral_indicator hK]

private theorem physicalAxisRegularLog_differentiableAt (S:Space)(north:Bool){x:E₂}
    (hx:0<x 1)(hx':x 1<Real.pi):
    DifferentiableAt ℝ (physicalAxisRegularLog S north) x:=by
  have hy:(physicalTargetPoint S x).2=x 1:=rfl
  have hV:0<S.V (physicalTargetPoint S x):=by
    change 0<Real.sin (physicalTargetPoint S x).2*S.v₀ (physicalTargetPoint S x)
    rw [hy]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hx hx') (vProfile_pos S _)
  have hA:ContDiff ℝ ∞ (fun z=>S.V (physicalTargetPoint S z)):=
    (V_smooth S).comp (physicalTargetPoint_smooth S)
  have hB:ContDiff ℝ ∞ (fun z=>nearAngularInwardDistance north (physicalTargetPoint S z)):=by
    have hh:ContDiff ℝ ∞ (fun z=>(physicalTargetPoint S z).2):=
      contDiff_snd.comp (physicalTargetPoint_smooth S)
    cases north
    · exact contDiff_const.sub hh
    · exact hh
  have hpos:0<nearAngularInwardDistance north (physicalTargetPoint S x):=by
    cases north <;> simp [nearAngularInwardDistance,hy,hx,hx']
  exact ((hA.contDiffAt.log hV.ne').sub (hB.contDiffAt.log hpos.ne')).differentiableAt (by simp)

private theorem physicalAxisRegularLog_grad_transfer
    (S:Space)(i right north:Bool)(c:ℝ){d R:ℝ}
    (hd:0<d)(hd8:d≤1/8)(hR:0<R)(hRd:R≤d/8):
    (fun z=>‖fderiv ℝ (nearAngularQuarterRegularLog S i right north c d R) z‖^4)
      =ᵐ[volume.restrict (angularMeridianBall i (1/2))]
    fun z=>(R/4)^4*‖fderiv ℝ (physicalAxisRegularLog S north)
      (nearAngularPhysicalMap S i right north c d (R/4) z)‖^4:=by
  let r:=R/4
  let E:=horizonAffine (nearAngularXCenter S i right c) (nearAngularCenter north d) (i&&right)
  let f:=physicalAxisRegularLog S north
  have hr:0<r:=by dsimp[r];positivity
  have hrd:r≤d/8:=by dsimp[r];linarith
  filter_upwards [ae_restrict_mem (angularMeridianBall_measurable i _),
    ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (0:Fin 2))] with z hz hn
  have hb:z∈ball (0:E₂) 1:=ball_subset_ball (by norm_num) hz.1
  have HN:=nearAngularNormal_bounds hd hr hrd north hb
  have hy:(E (r•z)) 1=if north then nearAngularNormal north d r z else
      Real.pi-nearAngularNormal north d r z:=by
    have J:=nearAngularOrbitMap_angular S i right north c d r z
    rw [←nearAngularOrbitMap_eq] at J
    exact J
  have hp:0<(E (r•z)) 1 ∧ (E (r•z)) 1<Real.pi:=by
    rw [hy];cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith [HN.1,HN.2,Real.pi_gt_three]
  have hf:=physicalAxisRegularLog_differentiableAt S north hp.1 hp.2
  have HB:∀ᶠ x in 𝓝 z,x∈angularMeridianBall i 4:=by
    have hball:ball (0:E₂) 4∈𝓝 z:=isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz.1)
    cases i
    · filter_upwards [hball] with x hx
      exact ⟨hx,by simp⟩
    · have hz0:0<z 0:=lt_of_le_of_ne (hz.2 rfl) (Ne.symm hn)
      have ho:IsOpen {x:E₂|0<x 0}:=isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous
      filter_upwards [hball,ho.mem_nhds hz0] with x hx hx0
      exact ⟨hx,fun _=>(show 0<x 0 from hx0).le⟩
  have hEq:nearAngularQuarterRegularLog S i right north c d R
      =ᶠ[𝓝 z] fun x=>f (E (r•x)):=by
    filter_upwards [HB] with x hx
    exact nearAngularQuarterRegularLog_eq S i right north c d hR hx
  have hdE:DifferentiableAt ℝ (f∘E) (r•z):=
    hf.comp _ ((horizonAffine_smooth _ _ _).differentiable (by simp) _)
  have J:HasFDerivAt (fun x:E₂=>f (E (r•x))) (r•fderiv ℝ (f∘E) (r•z)) z:=by
    have H:HasFDerivAt (fun x:E₂=>r•x) (r•ContinuousLinearMap.id ℝ E₂) z:=
      (r•ContinuousLinearMap.id ℝ E₂).hasFDerivAt
    have K:=hdE.hasFDerivAt.comp z H
    have Eq:(fderiv ℝ (f∘E) (r•z)).comp (r•ContinuousLinearMap.id ℝ E₂)=
        r•fderiv ℝ (f∘E) (r•z):=by ext x;simp
    rw [Eq] at K
    exact K
  have HE:‖fderiv ℝ (f∘E) (r•z)‖=‖fderiv ℝ f (E (r•z))‖:=by
    have H:=horizonAffine_gradSq (nearAngularXCenter S i right c) (nearAngularCenter north d) (i&&right) hf
    change gradSq (f∘E) (r•z)=gradSq f (E (r•z)) at H
    unfold gradSq at H
    rw [←euclidean_fderiv_norm_sq,←euclidean_fderiv_norm_sq] at H
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H
  rw [hEq.fderiv_eq,J.fderiv,norm_smul,Real.norm_of_nonneg hr.le,HE,mul_pow]
  rfl

/-- On a true admitted adaptive meridian the weighted physical
fourth moment has no remaining shrinking radius. No summation
over the infinitely many near-axis patches is asserted. -/
theorem nearAngularQuarter_physical_regular_moment
    (S:Space)(T:GlobalTwist S)(i right north:Bool)(c:ℝ){d R K L4:ℝ}
    (hd:0<d)(hd8:d≤1/8)(hR:0<R)(hRd:R≤d/8)(hRatio:d/(R/4)≤512)
    (H:NearAngularDLocal S T i right north c d R K L4):
    let D:=(nearAngularPhysicalMap S i right north c d (R/4)) '' angularMeridianBall i (1/2)
    let F:=fun x=> (nearAngularInwardDistance north (physicalTargetPoint S x))^2*
      ‖fderiv ℝ (physicalAxisRegularLog S north) x‖^4
    MeasurableSet D ∧ IntegrableOn F D ∧
      (∫x in D,F x)≤4*512^2*(16*(L4+surfaceMass)):=by
  let r:=R/4
  let e:=horizonAffineEquiv (nearAngularXCenter S i right c) (nearAngularCenter north d) (i&&right)
  let D:=angularMeridianBall i (1/2)
  let Kp:=(fun z=>e (r•z)) '' D
  let F:=fun x=>‖fderiv ℝ (physicalAxisRegularLog S north) x‖^4
  let G:=fun x=>(nearAngularInwardDistance north (physicalTargetPoint S x))^2*F x
  let N:=16*(L4+surfaceMass)
  have hr:0<r:=by dsimp[r];positivity
  have hD:MeasurableSet D:=angularMeridianBall_measurable _ _
  obtain ⟨HI,HB⟩:=nearAngularQuarter_regular_moment S T i right north c hd hd8 hR hRd H
  have Hae: (fun z=>‖fderiv ℝ (nearAngularQuarterRegularLog S i right north c d R) z‖^4)
      =ᵐ[volume.restrict D] fun z=>r^4*F (e (r•z)):=
    physicalAxisRegularLog_grad_transfer S i right north c hd hd8 hR hRd
  have HI':IntegrableOn (fun z=>r^4*F (e (r•z))) D:=HI.congr Hae
  have HF:IntegrableOn (fun z=>F (e (r•z))) D:=by
    apply (HI'.const_mul (r^4)⁻¹).congr
    filter_upwards with z
    rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
  obtain ⟨hK,HK,hCV⟩:=scaledMeridian_integral_image hr e (horizonAffine_preserving _ _ _) hD F HF
  have Hmass:r^2*(∫x in Kp,F x)≤N:=by
    rw [integral_congr_ae Hae,integral_const_mul,hCV] at HB
    change r^4*((r^2)⁻¹*(∫x in Kp,F x))≤N at HB
    rwa [show r^4*((r^2)⁻¹*(∫x in Kp,F x))=r^2*(∫x in Kp,F x) by field_simp [hr.ne']] at HB
  have hpoint:∀x∈Kp,G x≤4*d^2*F x:=by
    rintro x ⟨z,hz,rfl⟩
    have E:nearAngularInwardDistance north (physicalTargetPoint S (e (r•z)))=nearAngularNormal north d r z:=by
      change nearAngularInwardDistance north (physicalTargetPoint S (nearAngularPhysicalMap S i right north c d r z))=_
      rw [nearAngularOrbitMap_eq,nearAngularInwardDistance,nearAngularOrbitMap_angular]
      cases north <;> simp
    have J:=nearAngularNormal_bounds hd hr (by dsimp[r];linarith) north (ball_subset_ball (by norm_num) hz.1)
    have hs:(nearAngularNormal north d r z)^2≤4*d^2:=by
      have H:=pow_le_pow_left₀ (show 0≤nearAngularNormal north d r z by linarith [J.1]) J.2 2
      convert H using 1; ring
    unfold G
    rw [E]
    exact mul_le_mul_of_nonneg_right hs (by dsimp[F];positivity)
  have hGm:Measurable G:=(by
    unfold G F
    apply Measurable.mul
    · have H:Measurable (fun x=>nearAngularInwardDistance north (physicalTargetPoint S x)):=by
        cases north
        · exact measurable_const.sub (contDiff_snd.comp (physicalTargetPoint_smooth S)).continuous.measurable
        · exact (contDiff_snd.comp (physicalTargetPoint_smooth S)).continuous.measurable
      exact H.pow_const _
    · exact (measurable_fderiv ℝ (physicalAxisRegularLog S north)).norm.pow_const _)
  have hG:IntegrableOn G Kp:=by
    apply (HK.const_mul (4*d^2)).mono' hGm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK] with x hx
    rw [Real.norm_of_nonneg (by dsimp[G,F];positivity)]
    exact hpoint x hx
  refine ⟨hK,hG,?_⟩
  have Hratio:d^2≤512^2*r^2:=by
    have HH:d≤512*r:=(div_le_iff₀ hr).1 hRatio
    convert pow_le_pow_left₀ hd.le HH 2 using 1; ring
  have Hpos:0≤∫x in Kp,F x:=integral_nonneg (fun x=>by dsimp[F];positivity)
  calc
    _≤∫x in Kp,4*d^2*F x:=setIntegral_mono_on hG (HK.const_mul _) hK hpoint
    _=4*d^2*(∫x in Kp,F x):=integral_const_mul _ _
    _≤4*512^2*(r^2*(∫x in Kp,F x)):=by nlinarith only [mul_le_mul_of_nonneg_right Hratio Hpos]
    _≤4*512^2*N:=mul_le_mul_of_nonneg_left Hmass (by norm_num)

/-- Uniform over the original fixed-spin class, on every admitted
adaptive quarter-patch. The radius ratio remains explicit; only the
local weighted physical integral is concluded. -/
theorem fixedSpin_nearAngular_physical_regular_moments {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃dmax>0,2*dmax≤min δ (1/4) ∧ ∃C≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
        S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀i right north:Bool,∀c d R:ℝ,
          0<d→d≤dmax→0<R→R≤d/8→d/(R/4)≤512→
          (i=true → c=0 ∧ R<S.μ*Real.pi)→
          (i=false → right=false ∧ 2*R≤c ∧ c+2*R≤S.μ*Real.pi)→
          let D:=(nearAngularPhysicalMap S i right north c d (R/4)) '' angularMeridianBall i (1/2)
          let F:=fun x=>(nearAngularInwardDistance north (physicalTargetPoint S x))^2*
            ‖fderiv ℝ (physicalAxisRegularLog S north) x‖^4
          MeasurableSet D ∧ IntegrableOn F D ∧ (∫x in D,F x)≤C:=by
  obtain ⟨dmax,hdmax,hdmaxcap,K,hK,L4,hL4,H⟩:=
    fixedSpin_nearAngular_D_local (A:=A) hΛ hJ hδ hδπ
  refine ⟨dmax,hdmax,hdmaxcap,4*512^2*(16*(L4+surfaceMass)),?_,?_⟩
  · have hs:=surfaceMass_pos
    positivity
  intro S T hS hT hL hR i right north c d R hd hdm hR0 hRd hRatio hH hI
  have hd8:d≤1/8:=by linarith [show 2*dmax≤(1:ℝ)/4 from hdmaxcap.trans (min_le_right _ _)]
  exact nearAngularQuarter_physical_regular_moment S T i right north c hd hd8 hR0 hRd hRatio
    (H S T hS hT hL hR i right north c d R hd hdm hR0 hRd hH hI)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
